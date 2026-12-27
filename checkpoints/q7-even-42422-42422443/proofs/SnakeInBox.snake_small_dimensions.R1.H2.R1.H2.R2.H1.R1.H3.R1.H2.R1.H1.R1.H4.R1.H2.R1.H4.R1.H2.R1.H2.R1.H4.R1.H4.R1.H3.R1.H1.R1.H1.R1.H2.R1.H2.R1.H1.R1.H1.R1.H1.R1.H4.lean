import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s10858 : Store4 := (node (node (node (node (node (lf 1106053) (lf 8486430125394151096454) (lf 3490133) (lf 1106053)) (node (lf 96766553849992) (lf 16711852185) (lf 878300895061114926) (lf 96766553849992)) (node (lf 11342749833) (lf 139104396091627) (lf 107761266884616) (lf 11342749833)) (node (lf 8120639513) (lf 16980549821) (lf 129755526299716) (lf 8120639513))) (node (node (lf 4630585349) (lf 12175328519692063621130) (lf 3162479) (lf 4630585349)) (node (lf 1286285) (lf 1876069) (lf 1026927929907249210) (lf 1286285)) (node (lf 130303739076749) (lf 140203907735759) (lf 8781713103371979554824) (lf 130303739076749)) (node (lf 68723570810925) (lf 3178761) (lf 129754184122416) (lf 68723570810925))) (node (node (lf 10134610055) (lf 647183) (lf 900827138058944536) (lf 10134610055)) (node (lf 1581209) (lf 1612345298024710182) (lf 1135017070347386952) (lf 1581209)) (node (lf 1071961176731410574) (lf 8121131061) (lf 7305793435686459179020) (lf 1071961176731410574)) (node (lf 4228243487) (lf 3375401) (lf 4228243487) (lf 4228243487))) (node (node (lf 1206980094170578948) (lf 1744981) (lf 878307491728326696) (lf 1206980094170578948)) (node (lf 6912598055) (lf 1080990369708572840) (lf 138554572824700) (lf 6912598055)) (node (lf 1387172460663054372) (lf 2039993) (lf 130851414065166) (lf 1387172460663054372)) (node (lf 1630403) (lf 3547567) (lf 1630403) (lf 1630403)))) (node (node (node (lf 1138823) (lf 4899528713) (lf 3318163) (lf 1138823)) (node (lf 1253401) (lf 6107586587) (lf 878304193998700596) (lf 1253401)) (node (lf 1417261) (lf 8855504637150434525356) (lf 7231862342004387381256) (lf 1417261)) (node (lf 16711688377) (lf 17114816751) (lf 96768029491236) (lf 16711688377))) (node (node (lf 11074084997) (lf 1925327) (lf 3391859) (lf 11074084997)) (node (lf 10671579279) (lf 59930162274341) (lf 900827140743299136) (lf 10671579279)) (node (lf 1062946280693858444) (lf 8855513644349823500462) (lf 8781289767206029213708) (lf 1062946280693858444)) (node (lf 139100906021037) (lf 3178765) (lf 129754989428796) (lf 139100906021037))) (node (node (lf 13356032135) (lf 1695943) (lf 1135014318682636312) (lf 13356032135)) (node (lf 1351717) (lf 1071983720075411622) (lf 1117009268907638868) (lf 1351717)) (node (lf 35737416605737) (lf 7852564533) (lf 96766553096206) (lf 35737416605737)) (node (lf 17114325179) (lf 3522863) (lf 17114325179) (lf 17114325179))) (node (node (lf 1171471) (lf 2007253) (lf 1035935127954047016) (lf 1171471)) (node (lf 31339370061861) (lf 7449976939) (lf 1144052856904466556) (lf 31339370061861)) (node (lf 1396149973103722518) (lf 17114833147) (lf 8781496933888400261134) (lf 1396149973103722518)) (node (lf 55531042054213) (lf 3293509) (lf 55531042054213) (lf 55531042054213)))) (node (node (node (lf 1597579) (lf 1646791) (lf 3359079) (lf 1597579)) (node (lf 1253513) (lf 16913105052) (lf 1026927929504596020) (lf 1253513)) (node (lf 59927477755949) (lf 1957999) (lf 107761266884616) (lf 59927477755949)) (node (lf 137451705688218) (lf 1040505) (lf 7305703376888051138596) (lf 137451705688218))) (node (node (lf 13221798021) (lf 15906480325) (lf 3449251) (lf 13221798021)) (node (lf 1302685) (lf 15906676933) (lf 131954483134528) (lf 1302685)) (node (lf 61026184060967) (lf 16175194289) (lf 90169349013516) (lf 61026184060967)) (node (lf 106115557073053) (lf 3326221) (lf 130855037943876) (lf 106115557073053))) (node (node (lf 13490266249) (lf 1695887) (lf 1135014318951071772) (lf 13490266249)) (node (lf 55528894341157) (lf 16175112393) (lf 1135024766928781398) (lf 55528894341157)) (node (lf 12953460909) (lf 16712114357) (lf 90169483231246) (lf 12953460909)) (node (lf 4362543153) (lf 3473717) (lf 4362543153) (lf 4362543153))) (node (node (lf 1171597) (lf 14430134471) (lf 878300894926897196) (lf 1171597)) (node (lf 10920724719606218145828) (lf 16040943843) (lf 76974940848136) (lf 10920724719606218145828)) (node (lf 3825639465) (lf 17114816699) (lf 129753378816036) (lf 3825639465)) (node (lf 7822338331541218279556) (lf 3162443) (lf 7822338331541218279556) (lf 7822338331541218279556)))) (node (node (node (lf 7158066364012550996100) (lf 13490495625) (lf 3178861) (lf 7158066364012550996100)) (node (lf 1286173) (lf 14362984606) (lf 1135014320561684532) (lf 1286173)) (node (lf 103915728511141) (lf 13503516619794991923246) (lf 7231916385199915925512) (lf 103915728511141)) (node (lf 33539064504365) (lf 991297) (lf 8707745998485074772004) (lf 33539064504365))) (node (node (lf 4764852231) (lf 15906480269) (lf 3219847) (lf 4764852231)) (node (lf 1581215) (lf 130307497435301) (lf 1026930679290298440) (lf 1581215)) (node (lf 11142328850567662002214) (lf 2056403) (lf 107761535320076) (lf 11142328850567662002214)) (node (lf 139100905906333) (lf 3375385) (lf 8707746005082144538672) (lf 139100905906333))) (node (node (lf 1155211) (lf 6107603027) (lf 878296496611885096) (lf 1155211)) (node (lf 8412526040113556504708) (lf 16174882985) (lf 1144039662764933220) (lf 8412526040113556504708)) (node (lf 16174817457) (lf 16443547829) (lf 96766553096206) (lf 16174817457)) (node (lf 869299194305118384) (lf 3359035) (lf 869299194305118384) (lf 869299194305118384))) (node (node (lf 1450127) (lf 14430150857) (lf 954870334929666092) (lf 1450127)) (node (lf 11879653543) (lf 1639378441399517284) (lf 8707502788712033533960) (lf 11879653543)) (node (lf 4362543129) (lf 139105067180221) (lf 1622086) (lf 4362543129)) (node (lf 98530627489893313900199942) (lf 3244369) (lf 98530627489893313900199942) (lf 98530627489893313900199942))))) (node (node (node (node (lf 1138821) (lf 8486466154191170060422) (lf 3359063) (lf 1138821)) (node (lf 2080579607) (lf 117661972889752) (lf 878304193596047406) (lf 2080579607)) (node (lf 12416589993) (lf 132507057627309) (lf 108860778528776) (lf 12416589993)) (node (lf 12953526453) (lf 16980484285) (lf 130855037943876) (lf 12953526453))) (node (node (lf 2483134469) (lf 1679555) (lf 3211631) (lf 2483134469)) (node (lf 1548445) (lf 59930162520133) (lf 1035935129162006586) (lf 1548445)) (node (lf 130304812884109) (lf 140203907735727) (lf 78074720927756) (lf 130304812884109)) (node (lf 68723570810909) (lf 3211529) (lf 130853695766576) (lf 68723570810909))) (node (node (lf 11208351879) (lf 7449731143) (lf 1026927927625547800) (lf 11208351879)) (node (lf 105563720745112) (lf 16040911075) (lf 1144024269602144328) (lf 105563720745112)) (node (lf 1450033) (lf 8389566565) (lf 8781541968785162420236) (lf 1450033)) (node (lf 12953575611) (lf 3457321) (lf 12953575611) (lf 12953575611))) (node (node (lf 1206988890263601156) (lf 186924762046546) (lf 900827139132686376) (lf 1206988890263601156)) (node (lf 15503581351) (lf 1117024664419893416) (lf 139654084452478) (lf 15503581351)) (node (lf 134702859460773) (lf 2056315) (lf 7231916388498450808846) (lf 134702859460773)) (node (lf 1728707) (lf 3178821) (lf 1728707) (lf 1728707)))) (node (node (node (lf 1204359) (lf 4899512329) (lf 3514795) (lf 1204359)) (node (lf 153935386189846) (lf 16913170636) (lf 878307492533633076) (lf 153935386189846)) (node (lf 26941055082509) (lf 9298240007368015970476) (lf 7305649318299359805448) (lf 26941055082509)) (node (lf 11585104751533025091610) (lf 17114718399) (lf 107763145932836) (lf 11585104751533025091610))) (node (node (lf 13221568645) (lf 1925315) (lf 3252619) (lf 13221568645)) (node (lf 12819095695) (lf 13134604257418382426148) (lf 954870336271843392) (lf 12819095695)) (node (lf 1062952877965025420) (lf 9372022478413690945710) (lf 90169349013516) (lf 1062952877965025420)) (node (lf 139100906021021) (lf 3195149) (lf 130854501072956) (lf 139100906021021))) (node (node (lf 40134926082057) (lf 16040714439) (lf 900805696709787676) (lf 40134926082057)) (node (lf 29140078370853) (lf 16712081639) (lf 1135023667417153620) (lf 29140078370853)) (node (lf 1369129474381414440) (lf 7852433461) (lf 108861181181966) (lf 1369129474381414440)) (node (lf 17114325167) (lf 3309873) (lf 17114325167) (lf 17114325167))) (node (node (lf 9961593097067773902854) (lf 1761367) (lf 131954482937896) (lf 9961593097067773902854)) (node (lf 26940786647049) (lf 16040960235) (lf 7084360464600666636328) (lf 26940786647049)) (node (lf 1564857) (lf 16980599019) (lf 8781541969884674048014) (lf 1564857)) (node (lf 11953868501719538221060) (lf 3342661) (lf 11953868501719538221060) (lf 11953868501719538221060)))) (node (node (node (lf 1335443) (lf 13490512009) (lf 3408231) (lf 1335443)) (node (lf 1515673) (lf 138552693850268) (lf 1035935128759353396) (lf 1515673)) (node (lf 59926672416781) (lf 61030076833839) (lf 108860778528776) (lf 59926672416781)) (node (lf 1548349) (lf 1040449) (lf 7305757420083579682852) (lf 1548349))) (node (node (lf 1105927) (lf 13758931085) (lf 3473785) (lf 1105927)) (node (lf 12953313437) (lf 15906676901) (lf 1116999922857476160) (lf 12953313437)) (node (lf 34637904994319) (lf 16175177905) (lf 6936714439023520940044) (lf 34637904994319)) (node (lf 139101174472877) (lf 3162383) (lf 129755660517446) (lf 139101174472877))) (node (node (lf 7379454317793297612932) (lf 16040714383) (lf 131954482855966) (lf 7379454317793297612932)) (node (lf 6641602578041397330052) (lf 15369576617) (lf 131956697751652) (lf 6641602578041397330052)) (node (lf 16174686381) (lf 16980549861) (lf 7305649321597894688782) (lf 16174686381)) (node (lf 11806208975238779568176) (lf 3359031) (lf 11806208975238779568176) (lf 11806208975238779568176))) (node (node (lf 11879440525) (lf 1761479) (lf 878304193461829676) (lf 11879440525)) (node (lf 10920724715757726105608) (lf 16846282987) (lf 78074452492296) (lf 10920724715757726105608)) (node (lf 3825639449) (lf 2072701) (lf 1441840) (lf 3825639449)) (node (lf 8412634141899923931268) (lf 3195211) (lf 8412634141899923931268) (lf 8412634141899923931268)))) (node (node (node (lf 1089541) (lf 13490495625) (lf 3244397) (lf 1089541)) (node (lf 10537361549) (lf 17047339166) (lf 878307492936286266) (lf 10537361549)) (node (lf 130304007577765) (lf 13503584176538449985582) (lf 8707745983091911983112) (lf 130304007577765)) (node (lf 33539064504349) (lf 3252619) (lf 103365904662576) (lf 33539064504349))) (node (node (lf 10134560903) (lf 1695823) (lf 3416479) (lf 10134560903)) (node (lf 1286297) (lf 9003074083391570215076) (lf 1035937878545055816) (lf 1286297)) (node (lf 131403519221903) (lf 137455329886418) (lf 108861046964236) (lf 131403519221903)) (node (lf 9298010295745849426076) (lf 3408153) (lf 8781541988576371720240) (lf 9298010295745849426076))) (node (node (lf 1171595) (lf 6107619411) (lf 878297596123529256) (lf 1171595)) (node (lf 8412526040113757855876) (lf 16711753897) (lf 1117019164512288870) (lf 8412526040113757855876)) (node (lf 1482805) (lf 16443416757) (lf 107761669537806) (lf 1482805)) (node (lf 565315) (lf 3506491) (lf 565315) (lf 565315))) (node (node (lf 1155209) (lf 16711868629) (lf 1026927928967725100) (lf 1155209)) (node (lf 97318121808009) (lf 1639370194860933164) (lf 90169080578056) (lf 97318121808009)) (node (lf 8120705081) (lf 16980598973) (lf 1933420) (lf 8120705081)) (node (lf 98531217785703672605851654) (lf 3293521) (lf 98531217785703672605851654) (lf 98531217785703672605851654))))) (node (node (node (node (lf 1204357) (lf 1646665) (lf 3473751) (lf 1204357)) (node (lf 5838675991) (lf 136353804779672) (lf 900827139535339566) (lf 5838675991)) (node (lf 11879653513) (lf 9298240007368016167116) (lf 129751499767816) (lf 11879653513)) (node (lf 16711622837) (lf 1139548161054703804) (lf 129755660517446) (lf 16711622837))) (node (node (lf 4630618117) (lf 1925325) (lf 3309935) (lf 4630618117)) (node (lf 1302559) (lf 55531981545509) (lf 1116999922454822970) (lf 1302559)) (node (lf 846773498580074636) (lf 140203773452463) (lf 7305550241306580729868) (lf 846773498580074636)) (node (lf 106115557187765) (lf 3227913) (lf 107764756545596) (lf 106115557187765))) (node (node (lf 13355835527) (lf 5302181903) (lf 131954482806808) (lf 13355835527)) (node (lf 11208532131) (lf 16040911047) (lf 1026937276360065108) (lf 11208532131)) (node (lf 26941189365801) (lf 8389566517) (lf 90169483231246) (lf 26941189365801)) (node (lf 12953575599) (lf 3506473) (lf 12953575599) (lf 12953575599))) (node (node (lf 13758734477) (lf 1745107) (lf 954870334661230632) (lf 13758734477)) (node (lf 1384489) (lf 1117024664285675688) (lf 1135043458626453624) (lf 1384489)) (node (lf 134153036562613) (lf 8389615707) (lf 8707655914397899292686) (lf 134153036562613)) (node (lf 1859779) (lf 3195205) (lf 1859779) (lf 1859779)))) (node (node (node (lf 1335431) (lf 13490512069) (lf 3375461) (lf 1335431)) (node (lf 1261038683667218440) (lf 14228750492) (lf 900827139937992756) (lf 1261038683667218440)) (node (lf 59926672416805) (lf 9298226494919463764140) (lf 96766150443016) (lf 59926672416805)) (node (lf 137451705696443) (lf 140204511707326) (lf 129753378816036) (lf 137451705696443))) (node (node (lf 11074117765) (lf 1053955576194154634) (lf 3375481) (lf 11074117765)) (node (lf 1302671) (lf 15369789637) (lf 1026927930309902400) (lf 1302671)) (node (lf 1433647) (lf 16175194349) (lf 1146892) (lf 1433647)) (node (lf 106115557138589) (lf 3244301) (lf 108864805060676) (lf 106115557138589))) (node (node (lf 9740205143286557491204) (lf 13893165199) (lf 900827138327379996) (lf 9740205143286557491204)) (node (lf 55528357437477) (lf 16175128777) (lf 1144030866671910996) (lf 55528357437477)) (node (lf 97318524526761) (lf 16980582645) (lf 129751902421006) (lf 97318524526761)) (node (lf 17114325151) (lf 3375413) (lf 17114325151) (lf 17114325151))) (node (node (lf 9961593105863866925062) (lf 188022327492630) (lf 1116999921246863400) (lf 9961593105863866925062)) (node (lf 31338833158153) (lf 15906726115) (lf 1080973874617188416) (lf 31338833158153)) (node (lf 1564839) (lf 16980598971) (lf 1343524) (lf 1564839)) (node (lf 11953940559313576148996) (lf 3162439) (lf 11953940559313576148996) (lf 11953940559313576148996)))) (node (node (node (lf 1597587) (lf 13490512009) (lf 3457383) (lf 1597587)) (node (lf 32437673631771) (lf 17114521759) (lf 131954483036212) (lf 32437673631771)) (node (lf 33538124849165) (lf 69826438291503) (lf 129751499767816) (lf 33538124849165)) (node (lf 35738222026805) (lf 1024121) (lf 8781496945983028166692) (lf 35738222026805))) (node (node (lf 1006706695) (lf 1941709) (lf 3506553) (lf 1006706695)) (node (lf 1302681) (lf 16443547845) (lf 1135014321366990912) (lf 1302681)) (node (lf 61026184060943) (lf 132507124990128) (lf 7305649320498383061004) (lf 61026184060943)) (node (lf 139101174472861) (lf 3293455) (lf 130855172161606) (lf 139101174472861))) (node (node (lf 106507) (lf 22549217352) (lf 1116999920575774750) (lf 106507)) (node (lf 8412490009117514285188) (lf 16712081609) (lf 1117018065000661092) (lf 8412490009117514285188)) (node (lf 12953460905) (lf 16980549845) (lf 8707601871202370748430) (lf 12953460905)) (node (lf 12953559225) (lf 3424567) (lf 12953559225) (lf 12953559225))) (node (node (lf 1171593) (lf 1761431) (lf 878307491996762156) (lf 1171593)) (node (lf 92919941079177) (lf 1941613) (lf 78074452492296) (lf 92919941079177)) (node (lf 8120639541) (lf 8389500989) (lf 1540156) (lf 8120639541)) (node (lf 8412670170696942895236) (lf 3178833) (lf 8412670170696942895236) (lf 8412670170696942895236)))) (node (node (node (lf 872488965) (lf 1646729) (lf 3309933) (lf 872488965)) (node (lf 1286299) (lf 6913040483) (lf 900827140340645946) (lf 1286299)) (node (lf 130304812916909) (lf 140203907735787) (lf 8707754990291166740488) (lf 130304812916909)) (node (lf 68723570860085) (lf 3514795) (lf 107763951239216) (lf 68723570860085))) (node (node (lf 11208302727) (lf 647239) (lf 3383707) (lf 11208302727)) (node (lf 12953297049) (lf 1892455) (lf 131954818703432) (lf 12953297049)) (node (lf 131403384938639) (lf 2007157) (lf 129751768203276) (lf 131403384938639)) (node (lf 4362592315) (lf 3490073) (lf 4362592315) (lf 4362592315))) (node (node (lf 1269899) (lf 14430150867) (lf 878300894658461736) (lf 1269899)) (node (lf 3154452519) (lf 1117024664420122824) (lf 1135033563021803622) (lf 3154452519)) (node (lf 11363716799950966136868) (lf 206716307144760) (lf 108861181181966) (lf 11363716799950966136868)) (node (lf 581699) (lf 3350935) (lf 581699) (lf 581699))) (node (node (lf 1450125) (lf 16711868569) (lf 131954482970668) (lf 1450125)) (node (lf 11879653541) (lf 1639378441399517228) (lf 1114120) (lf 11879653541)) (node (lf 3825541145) (lf 16980549869) (lf 1949806) (lf 3825541145)) (node (lf 8486466157489772093634) (lf 3342673) (lf 8486466157489772093634) (lf 8486466157489772093634))))) (node (node (node (node (lf 1597573) (lf 4899528773) (lf 3539287) (lf 1597573)) (node (lf 5838725143) (lf 136353670561944) (lf 1035935128356700206) (lf 5838725143)) (node (lf 6789194545579406164104) (lf 9298240007368016167084) (lf 7305604282303086018568) (lf 6789194545579406164104)) (node (lf 12953526441) (lf 2089087) (lf 130857722298476) (lf 12953526441))) (node (node (lf 4630814725) (lf 1695939) (lf 3482023) (lf 4630814725)) (node (lf 1288063580369010710) (lf 64328745918533) (lf 1135014320964337722) (lf 1288063580369010710)) (node (lf 1062952877965025444) (lf 9372026984762366017742) (lf 8707502790911056789516) (lf 1062952877965025444)) (node (lf 139101174472891) (lf 3326217) (lf 108864268189756) (lf 139101174472891))) (node (node (lf 13355901063) (lf 7449731087) (lf 1116999920173121560) (lf 13355901063)) (node (lf 15235063971) (lf 15503777959) (lf 131955624009812) (lf 15235063971)) (node (lf 35737416622121) (lf 7852564565) (lf 1163278) (lf 35737416622121)) (node (lf 17114341567) (lf 3440943) (lf 17114341567) (lf 17114341567))) (node (node (lf 7527046286980775231620) (lf 1745093) (lf 1026927928699289640) (lf 7527046286980775231620)) (node (lf 22542605918217) (lf 1925227) (lf 1144050657881211000) (lf 22542605918217)) (node (lf 134152768102564) (lf 8389615675) (lf 7305757407988951777294) (lf 134152768102564)) (node (lf 1613893) (lf 3227973) (lf 1613893) (lf 1613893)))) (node (node (node (lf 1597575) (lf 13490512069) (lf 3457381) (lf 1597575)) (node (lf 1253527) (lf 16913170588) (lf 954870335466537012) (lf 1253527)) (node (lf 33538393350157) (lf 9298240007367613317292) (lf 103363220307976) (lf 33538393350157)) (node (lf 1126004373065261210) (lf 1040509) (lf 7231916400593078714404) (lf 1126004373065261210))) (node (node (lf 13221601413) (lf 1679557) (lf 3408249) (lf 13221601413)) (node (lf 1564831) (lf 15369789605) (lf 1035935129564659776) (lf 1564831)) (node (lf 26941189316623) (lf 132507192107185) (lf 108861046964236) (lf 26941189316623)) (node (lf 139101174472885) (lf 3293453) (lf 129755526299716) (lf 139101174472885))) (node (node (lf 9740205152082650513412) (lf 1958095) (lf 1116999920441557020) (lf 9740205152082650513412)) (node (lf 55528894308389) (lf 16712081637) (lf 1117010368419266646) (lf 55528894308389)) (node (lf 132504104607919) (lf 16712114389) (lf 130851414065166) (lf 132504104607919)) (node (lf 1581121) (lf 3391797) (lf 1581121) (lf 1581121))) (node (node (lf 7600842271574514024582) (lf 1761491) (lf 1135014319756378152) (lf 7600842271574514024582)) (node (lf 31339370061833) (lf 16846266603) (lf 76974940848136) (lf 31339370061833)) (node (lf 104465954029718) (lf 17114816747) (lf 96768029491236) (lf 104465954029718)) (node (lf 8412670172896167502018) (lf 3227975) (lf 8412670172896167502018) (lf 8412670172896167502018)))) (node (node (node (lf 1597603) (lf 1646789) (lf 3539303) (lf 1597603)) (node (lf 711654513434574986) (lf 17047404750) (lf 1116999922052169780) (lf 711654513434574986)) (node (lf 59926403915789) (lf 13503584176538450182222) (lf 130851011411976) (lf 59926403915789)) (node (lf 35738222026797) (lf 1024065) (lf 7305793448880598712356) (lf 35738222026797))) (node (node (lf 4764803079) (lf 1679501) (lf 3187075) (lf 4764803079)) (node (lf 12953313433) (lf 15369543845) (lf 1144021520621748288) (lf 12953313433)) (node (lf 61027123585039) (lf 1666398940121808978) (lf 96766418878476) (lf 61027123585039)) (node (lf 103915996946589) (lf 3326223) (lf 7305757426680649449520) (lf 103915996946589))) (node (node (lf 122891) (lf 5839167571) (lf 1135014319085289502) (lf 122891)) (node (lf 8412526037914533249156) (lf 16712081577) (lf 1135032463510175844) (lf 8412526037914533249156)) (node (lf 132504104607913) (lf 16980549813) (lf 8781388847497343172622) (lf 132504104607913)) (node (lf 12953559217) (lf 3522871) (lf 12953559217) (lf 12953559217))) (node (node (lf 11879440521) (lf 14430036119) (lf 900827139401121836) (lf 11879440521)) (node (lf 11342766245) (lf 59930565189677) (lf 6493893499862860808200) (lf 11342766245)) (node (lf 4362543145) (lf 16980599021) (lf 1605700) (lf 4362543145)) (node (lf 1630279) (lf 3211601) (lf 1630279) (lf 1630279)))) (node (node (node (lf 2483101701) (lf 876623) (lf 3342701) (lf 2483101701)) (node (lf 12684861581) (lf 8634112179769926238370) (lf 954870335869190202) (lf 12684861581)) (node (lf 130304812884133) (lf 140203907735783) (lf 8781541966586139164680) (lf 130304812884133)) (node (lf 35738221977645) (lf 3383707) (lf 108863462883376) (lf 35738221977645))) (node (node (lf 13355786375) (lf 909391) (lf 878307490654584856) (lf 13355786375)) (node (lf 1581213) (lf 1612349146651181094) (lf 1117002671837872200) (lf 1581213)) (node (lf 1071953480082833550) (lf 8121131109) (lf 130851279847436) (lf 1071953480082833550)) (node (lf 4228341791) (lf 3490079) (lf 4228341791) (lf 4228341791))) (node (node (lf 1155085) (lf 963886882651390098) (lf 878304193193394216) (lf 1155085)) (node (lf 6912548903) (lf 1117024664420122792) (lf 136355549569144) (lf 6912548903)) (node (lf 1387172460931514421) (lf 2040053) (lf 129751902421006) (lf 1387172460931514421)) (node (lf 1614019) (lf 3408193) (lf 1614019) (lf 1614019))) (node (node (lf 1450121) (lf 16711852233) (lf 1135014320024813612) (lf 1450121)) (node (lf 12416524453) (lf 1639378441399468076) (lf 96766150443016) (lf 12416524453)) (node (lf 8120639529) (lf 139104664527037) (lf 129754184122416) (lf 8120639529)) (node (lf 7896134315035445444742) (lf 3391829) (lf 7896134315035445444742) (lf 7896134315035445444742))))))
set_option maxRecDepth 524288 in
private def p10858 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x82c01a824107520eb42e283a500da01ac02786430106070406e817d077910ce21980f084af095c13145e383c2178a1d0c03504820b0c1d086428bef092c2fb4645847e09520fcc24503f107be11781ee874700841d1864287930f2420b464384160084026464187560fdc12a463f8482095231ec5eb04a9179601285e503d518ee11e82548c7300d4027439b83b60e6a31bc5c50b8d0fc6174823f07e118d601c81fa8be7027402e41f9807207e2210c01d006a10c403585f3009a0704041814501ba1082319c03703f10c3e2f581ea8427084c029827d03fd0c1e1838225061d0dae1b5822c8c6308dc050828c8c5f072c1918140843f087c316c3f904a918ae1208255076e01b22f4c023022e018a194c32f04a60ca21f7c3ef0815170e1b9828a86430c8414b81cd07190ff61fc840a81270f0c1e8408f8126023c0b743b7876e0ff22dbc3a707f9101e120840687df0fbc1fc42fb803a0bec2e180628acf17a40314407847a16dc03c856684db101c136418f86da063a2e6c039048a01aa0fec21b03f900fe01f81e104260f8210ac03f0429091e12385cc8c530a44146835506d60cea313c211084d1896022860f83c2183a1dac4090769188e133820d03e11886017823304ce085c0f84215842a109a30fc2e905f518760f484ac8c37094411646198082010c0b74617801a035a203c169080d1856024816e884f092c2134613858a0b822fec239024200b40334203858e080a2fcc10b00c507f611881fc87bf018c1ef81ec85df0bbc176833a857308c415c443785d6092c19684368027004c06a42b9857217e22fdc10b01d617f41eb437786fa0ddc2fd833a8c170bac08d860a8bfb17f42fa41fd856207f2308c20f03e5183e10883e08c1b0bac305c32f0611172612385c88c130bac19683088c030ccc15983088bef0b1404b424f849e08b22f7c273012d0e8e1d181ec8ba7093c2fb45c9806a173214fc0c7053d10ee00e80608873092c21bc2c506510b0e01a806a855f044c2fa429f855e0b0c14f4431806a01b21b8c24d008a01ba0e4c10100a506361b881c9031910ae09a85c6840308441004427858a0802210c01d0b910e6e012839a881708f4300403d83b600f21c5c24f07150f8612485d283d7076c0f541ed83b607b20fdc1dd03f501ae02b806a83f307740fc406180aa01821eec24b0bdd0f261f083c887ab10c41ea43b787ba0eda110c439044110062058400881f109c207433788760cda1f7c42b07dd0fc621b83f087e710dc210422187e608821f8c3f10441171e12280570b8d07f601581f282f705fc0bd409783c207f2037c05b00dd017602e809684bf078c12f406780b2019a0f8c1df03e1080e0f0820283ff07840ff429f83ca0a7a0f7c1df03dd07d60ef81f483e7077c0f943a387ca0e8a2f1c24b0459140e1178502884b09242f1440988121092156c2ad056a0cea2f6c2510bd900f6012811705520e6a01dc03b0079039607282bd05c100f601e816e8c0f0ba418d45c98be601340be85c88c0b093c14c441b88360bea301c207004a180c12a43a787ba0e9a141c26b01120a0a301c3f707560182300c20904a900c60ef822f04ce00c40f843d7806e17ca07fc0ff02dd05a60b483e107ad17fe1a6838481b700a408080da887b077c117821b005610f22fec3a3075710e41d545fb83c608b22fcc1df006207ca214c4b7072212ca088c23d02210cde21483368b4f003406a43bf88160efa088c1110b4d0ffe17982f10675044608883750b650eee1dd83fe87170e2c14d455d86da0632297c1e506750ec61ee83b082230444120855c8a07099c1464111815a04421eac3d502d1044628185a7022216ca281c5030a5e090411f856b047617de11b80a105360a34148838906aa0e12297c0710a0709042a5852f00ea140a297c5850a5e00742f845f5803a018a2f8c21f0be117ce00e804e8be3018c2e182fc8bdf0b141078200879710241e545ed815a0a6220ec0df0b790ece204841c864308a414c431d86420c7411643a1876610dc1d045eb87ca0fda2f4c3b107ba0ff21d2c42b0749179e04a818a8bcb0f7c03143e588720f9221ec26703e10f7e1d883dd07d50f6621e83d883a70f7c0e94415882a057a1e9c3d302bd175e1a085d68bc709cc14c45d782ea175a0c3c1cb0651055e0c381c702ae07622e4c0f102d217241e045e1817a0a420d7c1af03060d5c0b243c3884e0f0a0c8c371032110b6216835c886b0d041ae414f80b6053c2f0439d873a10d22f0c323027d177e1b483848bbb0cb41c6443386ba0f0c21384328bb7060c0b245d982fe0d0406585d786ba057420ac3cf085d1016202842708290f4e1e9808a877710ec1dd43d387760f3e21d83ce873f0e7c1e98168882310f420843bd81160ee60b485c907710e761ce83bc8bab0dc419d4589841201fc2884403873e100c2e044eb8b12168408b853682830da41c6413f827e05b40a0417b82f605d427545d384e607fa20dc41b07cf10ac1f3420183c208021cdc063075a0e6c1f381ec8ba3076c154802703d9173e175822c8b9b04d4036406380aa018a2e5c037009d01b602b806c87db10dc1f645c9887a0f4a2e3c03900d9171621b83b28b87107420483ae8b83095c13645bf83920dc40c740e3864a038c1644103853a0aaa07cc10301f205ba2dec29d057d) (ReplayFast.packedGroup 6 0x5ac0834055847a0154301426984d20a2a176c01f01d6172a170c10b05c10a0e1338282816b081c05a42a3804a0a8a171c0ab001508c61ee8001046104f6089813c836f06dc06a41cb8646072c1c6420d80160202079c20d0002188a049c15d012603ca170c1150b350b1e014861700a50aee1f7864e8563090421842a984220b1417142a7841619141db85c88547081c0fd429380ee002a118c2310562184206dc11f0566036a147c5c507ea1802144c20b01fd09de103806c805f00bc3114263841601b20f7c22f04ce0a2c13181ee84eb0d6419d426f874a0ff2114c22904de0c82132c2b70601098e15082f884b3187c15083008477162c08b8538840311c4067847a83d7169408a858a815b02b42e8414d804a0eac1f2806103da07ac04c814c83b70dec1c041a7822a16a20a6c2a104c20a4a036c07f00da02d403681a7004a018c1d683e703da0a8419983ab07ee076c322854f05d608ec0a6854a83b708d4306820080db151c0d384fd021200940ed809900da10ea0edc03504820ccc01281db054207b419f83e307d617141d382590c71076e11a8309051a0bb40ed41a7815615ea0a6c1a7029a10e212cc17d006a10c403580dd047d09360558514847f020c0e083bc840319142b041d3843a0b820bfc17f086502ae03c80aa82630f3c0e940ab8402082c05540a984c202a2055c54701560804120803d0261080603f84fc83b7099431440ab807a00941cd82a1016a0804055855703b6159c1988211034e17c41cb815509d9080605a85e504c20e6c1508025015603f42b385f106e60dd413a81430ad2101c19881a683ff0aa418685d083b708ec2a941a78422184a098c63f07ea0fe42e283a5084103de15083de81870c3c12a40b5804a09042b340ad847e18f2055c23f0acd02a61b982748087070c0d3855c8017002c2b9404186a60aea005c6250082010c1038075041614741f980250c9a0eac1d7840907660ea4089805503b6199428f82e907e2187c17e8365054e0a8c1748251015a0c1c14d812d02620e1c07b83170016195405484130a0e0a2419b4045847e0c62021c28f04c6010c022823f0b450116020828f0b42098c02182f7018609541fb83fb07ca10243288261049a01142d1820104220af416381ff063209dc0968371015602d42028286818700f4012805503b6030c12c825485ef108c31d40438622010c32e859e808708f401b804284c701d4147850c84b30fdc1fa83f907ca0fb41d2865103da0a9c17b822104b2167c0fa864f0cc605f406f80f104c610041e2428f808215ec012864d07560fdc08985e504aa192c130860b0cba0dcc088827581460a3a12bc08501160eec12b423b804a07ee320806282df0d84142413d8216163207bc251015a01ba020c0710081030e11f823d0b75010e010840b07ee0fd41fc83e507da0e94329813d03d90106020820b0b81010629b85c10a7a03dc0208043008a07ec11f823d0222150c05180ad071605bc04780c283f7011429d825507ea0fb4319826b0bd904f601081fa81ef0d6c07b823f047a04f43128542827b08ec05685ed00de09cc13a838b027a0444047816f0146030e0ea80c281ef09541fa83ed07f6102407b832484030934100440586c205ba192c251015a17b4037826b04e60a6c0968633070e181c2a140f7804209541fb83e503da0a8407b41fb87ae18cc0fd8663010a101207bc253015a17b4037827505360e2c09e8325064603da054c0a90be5170603a84f0838b07140ec40f782de03dc1b082de884708fc11e86250b7510162e084050839106617482fc87e71974289435b81fe14c218dc3470207040c2de8411081906de0db80d6839300a410e81c8861b0fa41d982fe843f087417240ff8ba2009c154810d07ce087c1ad40f781ee03fa183c2e908460c6c1c3829a82770fcc20c401385d604ea002c00500250a4e11a830705260c32332c23f047a147a31dc0250acf159c12a411d823a0c2a31ac2430c65182e11f857c8c03081c12a45eb840e18ea069c007002e034a09dc2c502750e8e1c180a30521084e0128207042618ea19fc20b0745003608d800c86530cfc1ae413b82760ca221ac11b0c010916122863482c30d040b0441b82ea10d21adc41b03d90bc60d6835a853f0bc414f432784260952185c2350615084e2f581ec801b08d4082833300521804159860b01aa03140638229043a003417082e504260b2218cc2e90631061e0c383268cc700dc321464f847a08243274661824a182232fc273042217da32ec0450c4d14be0f1852e8cb7007c07583d68cb30114106465785620c02311c22f0c4508ce0178267046517e61a2815e8bb7016427843d5830a05921e3c3d5078e04e21adc35b0bb50c2e1c1830a8bdf008c2fc438187020cea195c22b06550f5e01b820907ae102a124c2490bdd191e13986468b4f00042d345b7848200d412a83d78b6e013a0fac209081616dc1eb402b805607d20b0c17502c1195614e82c084730bac11a824e82430acc11c81210c11194e010820b03d5194601281ea8603085c13381ee852708d418082928c9f00dc0fd42f986e60be2326c11300c5192e08985f087c30acc183420d83c208341f0420383c20f82024c049040518560238614846708cc0f84641847a1902324c03504820134316c3a50c59191e124829680db)) (q (ReplayFast.packedGroup 6 0x10b2046c08d02e202f41e683cf082210bc2de835d09a902ce245845d028e1202032c48f095613140328464812b15fc0ff856e80df124c251848708d2136c2578175037a051c08640438022003c0218123037209fc0b64043801e08740088043001602040a080b9016606cc2e9401589be125400a85d6808705440a04015829e134a008c22b04460794008822706ed003e0378015001e089c14b829b04f602e40ea82cf008501be00a825d0095010e02181308097012c05f828480870e4c1604015802a089400a822701720a6a00ac0150086052202ec1e503c6059a021c043002a003c09f82ac8087006402e84e1002b00540e381590182017402180190892139405b8499030601bc06581d9094e0d8c05c80bf0326115c04a8450816f030402e801908920d0420d842f079e033c0c68193016d033e0ad803b00ba11fc09481570bb211ba021c01500ba030401d800f008611fc22484e509ae05dc0f4842f09960f3c067849901a20582067c2f10509010e00a80c10076003c0ae813f067a0d5c0bf8043019e05bc0f4817902e611ec20d8181033210520b7c48f098a11e406881990bad033e24f81e90941005600a801900950056067800f095a07a400a84aa819f003c0ca815d027e0d4c0e581e90732132200cc35302b9005609f804a801f003c00a801904ba012a00cc00f09520e6425f401589520e4c261400f830a003c060815d06aa0d34143400f832206140f281e3098612f41c884bf05ae0624167834d05960cec1b681af093a12e42318223002e001c24680d7019e003c0da81b3037e11dc03380f4801f12ec2618017000e003c00a80bf038a0064242816f03360c542ca419182b212f20c2c05d098105fe26484bf03d213520bcc44103d2110a0b9c35306ae12420b3c3570675057e0cf8472828308ec258413f86aa057206ec31106d207940f1862f063e0cec22d846906a603842de8466819707940f182748097012c02e84b4817b0d2c0af40b782e6057a059c1c7028101761b9805c814f0ce4114409d85ea0b8a049c0cb08ce11740688458811b037406f848680bb088c148804b014e017425882cf095a04ec04681670125023602580a7011a122a049c4ab03d20b54254408d8096029c02e84b1059e12b41a1808d096e0b2c25782230516028c04e828104fe16fc21f82d70952126c0b98461033a024a053c05d044e0a1405980a704f60a62053c223051501761ca805c80df070c0c181a503b10176046804b0966139c0e3805d030601bc0ec81ad050901be02584b302b2052202ec497009612cc02e81a3014d017624b805d00de04fc22340a7817e113a037c04b0966088c2f0405d809612cc04684e7038e00541e683d900de111c05b80bd08aa0174227817f03221292037c08d09ce01bc041808508aa0a54267406f809612cc24b80bf00de113a046c387036202341c784e0811b0b54167838f09ae0e1c09d8227098207a4265827b052d012e0e7804b070e065a025c195072e029c121839709d20b2c26e84d7027607940f182d705aa11bc26081e909960d3c2ea84a701be06f4140844902f2012c13d84d1010a0ee40464167869e06140b281b702cd0b0626184d903d21332156c4d303d2131a0cbc197096e0e3c25a41d583aa12c212ec34d02b9090e1cb84e0844b0894214423b8732137a112c3990726139a100c39908d907561c984e283970e6426a41b7802e001c16782d7036d029e16784e08117114c22284df092a020c0ba808a812b025404180a6837708ec2d741a18446001c0d041b183620e441ca84e8836313941c784e6834302fc03340cb8402032c0668490832f0e5c1c984e8832b0e5c1cc84e482ef0604194415d86d214ba0abc157017e06ea0a7c46b019e12520a4c4e1072a137a09dc1df0aed04c630e84aa825704ac23a8199091504ae0cb819508e104a609484730342129a094c199033a11fa078c2f9078203c2091c3690bfd0436098815e80df05cc1a281a307a501960bb829d01be033c1a4815d079a0f44208840f0786107416082ab01e2089417482430292181c09d82fc807700ec0a7812a8077056408681b1036602e4142806503aa00ec04081c704a201ba032c12300ca0cd201dc07b021a056406081c70366075401d81b103920a44181812880df1864037406580b2019418e4093819e012c049413f82e617e2095c10d036206cc14281cb06de056419183350606186c09f410d82b204341b480bf07120a4418183348117106c1ce808a821b071c2ee8159038e0e3405c85d3025503d608680f50a79043607a810c837f0de41bf852e831708dc03340f7804a0e0c1858305021203da053c1bf0316029c1df83da844b03740a380f0841f08242fd417f86ce05fa018c21b006101ae2db862b04aa192407380ed07ea171403581c101060f1a08ec2eb065e0472046c085011906ae1a883d4831f06ac0c7409381be024a0f9c20b0b6d00061ee8001041e17dc11282f303e207cc12e82ac85f30704041839e85ef082c324428584460a42062c02901890436275810d0a6104f600585b881eb04f427540c581ea03120bfc1bf0bcd0066225844d003105be113832a815f051405740c5818a03520b6c223051902be06e817e811f0acc172404984e6080c21280af00921854047816e81130224142416b80b6094c2e7410782da) (ReplayFast.packedGroup 6 0x39c20582bb07ee0fd42e283ed0b8e173431981370626020c110825b04d9000e01e80270006050c1048016807b000c00d8079015d009e001801b002201fc278401b8006006c103802380f201b200dc56d0036195c011801b009608d41d181ea8047006c32b85890005006e001803d004e012c011811700fe006c28a4027800600f4013404b804607ea01ec2090b1208bc011830104ce140c1458099014601841d783b3007a045c0d3403d86e60a8403f82ff0a29009e0118011047a06ec2b3401b806e08f4281809908760ea402583ac8007006c05d801b0ade000c00d80270546084c06681f50a19009e013801b000600f405a81150b3601461038066807b006c03a8548804f000c103803d0036079c00880a701ea02d200dc027003602f2013c01b004e00440018051040e03fc04a84f0804f000c01382a100a2006c00880870212023411a86090a7d023600880f4810f000c2f583f507da17141fd83cb040e009c1528051011a171c2e6824503f204bc09982bf010e105c0b480e903a2052a046c00300a2006c03a80270542081c00880ff011a08d429482eb065a182405f830480a3004400d865b09e2000c00d80510022032a057c0110a45023600585268083081c11e85eb07ea17141f685c7048a04bc020401b847a000c10380250ace042c2b640038ae6006c04685ef016e0ea42e2842b015e000c05985af0ab6021602d80848167006c04680b70bde042c11e80230ace08141d7840907960ecc00182f505d2187c20c82a1016502de05780030b6102be00d808d015e10f42f7810b075e0ecc10782590cae1452059c335072e0e3c0a580e5062d02be00d808d000617bc1d783b30216083c21e80ad0cae1482056c22f04ce0c0415080c0811b162c00d808d0cae15c2046c0d1087a13ea00dc01b017a10f432d80ac8037004429c40038006033c05b801b0ac60064057401b8ab601d4046850901a2006400d408d841e144200dc599041e146a001c0cf016e195c0638217045e099c0f8801b06020a840628217045e099c0f8801b00060c0415a843d0cae140c1458099014601841d683a50166094c046838481a308f4104801d00f5033e05b80bb002202f432d80ad019701d429140b7816e10f42bb40bf8706049205bc0bf016e032c28c82090b1e0c4400b40cb8cae031e18082a10afe15bc2f48117075e0ecc133822f018102de06380b70a21031e11782670cae0c0410b82a103e2006c0628571041e1412062c1130c9a0ebc1d980c18b860bfa05fc0110a6e0044277865b017b004429540bb802214da05bc01d041208f40fa840b0ace0fd40a28636815b0044278407b8226159a008c07b0022081c1048511040a08ca038c0710aa1029e09e85648023004403e85728023188400880b70aed004600882f500f602b428840118c42028400885fd0af50046038807b047a029c3168010814f15ec05380b980b2001a008c545002213ca05bc021006e08f420583d701860c9c1fa83f901de0d1c1f683a50c66095c32140ad83ce050c05680510a2e17ac1fa85c507da17340fc80a504d61812059c56509f200442aa40b189ee002c28c40af8b3a002c2ac40ad89ea002c288409580420aec1eb80eb0129029e2bb80510af90216128808480570cc4015409b818a031c16481d2812b0084104823d07ae037c0204085846a021411a809b0129027e005854c8077008401d83d68087014410380ad0042010a013c23d040e009a04dc37d04d1025605382ee812716bc149855e808700e432283f50c56171402185cc80570b9410d82b700560d3c08283610502072416385a702320592003c00704710236003836a8117001c1274085800e08b2037c2190571019e1c1806700d704241514067829a0fdc2f54065823e0f8202ec23508690146120805080ab04d43154027804e0c9a028c28f0855012e1f683a50c66013410b828280870aec070820907ae19240be80f080830c9c18d80c2807708f410485eb064e030c15d83f507f20d1c14e80df07da0e9415581030c6a198c206808508050066003823502d5005e01a8241003e01aa00ac3c90271004610482ec800f001c09d400f80420bda003c04b001e001c00880bf001e001c113816d04f20a5a008c1d505aa0892003c043007600441b4805d001e088c003801500a20b6c00b8143041a019c05d80b10115005e00c800700760da402e8017001e005416980d900a2004411180550b3608340838067013606840c7804080ab05540c68575008304ac24d815f09110066007801505b60144021803b002200640aa81408033088c003820d013e019a00ac25d002a00ec1b4805d0022034c0218223000e050423e81b500ce075c07a401580820cf401d81e103ca010c008812306d20174069801905be038c0c6809308fa005426f84950332120c057845e808300442ef401983ca077c020401586d2017400c8014808700ec1b4805d001e088c16c82d105aa18bc297813f01a6024c19e8043031a0a3405f805500de04ac24184a5015e11ca02ac09903c2164c02a80a10a65010e0f281e303b500ee008836900ba003c1028017000e010c16c82cd05a20b540a980d7024e054c01d810903520192037c20108c101961b9838706d2017409f81930c5e14bc19e806f00ca001c19a8311002e035c04a80b3011a0374236841102f6))) (q (q (ReplayFast.packedGroup 5 0x1c29240098156005a000c0010b3a000400180f30b3d000627e80010012004631080108013000401785768003007c0118001002200142c0824b000a0cc41628211001200940c382e707fe0d7c15482dd01fa0a840dd82fa8003008c000801a803f008c00f80030cbe1502011c57701e6008c00180170b6a0ba410b850303de026420f83b10875008e00186570b09007e001853b0003092c19882c50002061c0124019807e006a00ac02103e5004e09a80448023000c2d6400d800a15f2004c271012d001600c8004800f08440244005800e0acc19680090202087c00382b30012001410e810101220042004c0070242020401380078172008c00182eb000e007c29a850b065a006400486570b2d00262a98241003a08d4105826301ee00542b34007801a001c00180230a25001e00680230012176c0034009801a008c00c80070012109c10280810462004c288400d8006003429d801f800e0024313400d8052000c00686570b59003600c832d003e08d4175820b04c60032014c02900460064040400d81ee0b842fa83ad07ce0032014c11d0052098c21b8231025a07ac2fa83a90b8a0ac42ad402985d608d402d85e28027004c03640258c4e011c30a80f906c20aa2011c2150037000c2bc4017800614ea00ac2e10b22043c2c9400d83da0a843304005843a0012001c00304ca15dc006801b002e010c00a40178036003400b80ab013a03442ac401b8052003600d8023002e01a413b8039040e00340158015802e00941038003019208f42f580c304260fd41a385c507da171c2e682450382038408185bd00f60052015c0550a19008e00b8207001a08f4011824d004a00c40154023840e005c011800d09fe005c028800d0546043c287403180f602c2015c00b09f100a600180c90075006e280800d80fe000c0188577047a081c0068017004a01ec2b9400d8af607dc001800d0622006c0fe85770ae6005c0288025040e08f42b3810f0ae9006e08d80fb00520acc199809b01a9003600d800d0b0e00dc00d800301f60adc10d802a806f006c00b8077001a09dc2d7400d801a000a00dc01b0af601bc001401b806e16bc01b80030036160a01bc03d008200dc2bf4041812600f6001803d0036168a01ec01700a2010401e82a28083005c00182b3046a01ac304400582020cb4047829f056600a408f80db00ca169c002816306f2014c19d827d0502097a01ec10f0b5500de00b802500060324020402785d6017200dc091046a0acc0808609065a0874047811f002306ac16340038022000c00d8530802f00442964003800600f40138057003e00dc104823d03ba09bc026804f01da) (ReplayFast.packedGroup 3 0x1c1058035048218ac00a800f04aa04bc07783f50b8a08fc16140078012001400680170286002c00180210416001c00d865f0286002c001852500f6044c2f285f101520442003c0070ad5006e1448059046e0284318808b0522098417383730ca60fa41d982fd021201c4016818a802f003400b80048027080c1248033057a091c1da8012801313f4002800d0286002c00440178286027a006c4fd00361894006800500130a9c2a340058ae6005c03980170012001404240098006000400f80090b65007e312801780fa0004105806d002e000c000853b0c8e1094307827304220734052861507420d8404440178006)) (q (ReplayFast.packedGroup 2 0x142d8400b81e6000a004c62500070024001853b000a0042004c0050002001c089801d00c60ebc1d9805f015a001400185ad000a14e4003800500021894004865f0b61002615780090751001e001800b0b66195c003400b800e00bc00280010286020432c8006801317142e4855a800f15dc002c4fd000a) (ReplayFast.packedGroup 0 0xc84fd0006197c004800b00060014000800704220034009855a801b))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10858 : (runProg 5 (evenMask 217) (s10858,get4 s10858 0) p10858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  intro h8 h10 h21 h38 h48 h52 h56 h72 h74 h85 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6181 u10 10) u21 21) u74 74) u85 85)
  have u89 := (R (R (R (R Z6182 u10 10) u21 21) u74 74) u85 85)
  have u59 := (R (R (R (R Z6183 u10 10) u21 21) u74 74) u85 85)
  have u123 := (R (R (R (R Z6184 u10 10) u21 21) u74 74) u85 85)
  have u40 := (R (R (R (R (R Z7219 u10 10) u21 21) u74 74) u85 85) u104 104)
  have u64 := (R (R (R (R (R Z7226 u10 10) u21 21) u74 74) u85 85) u128 128)
  have u47 := (R u64 (R u48 (R u40 Z2443 40) 48) 64)
  have u46 := (R u64 (R u48 (R u40 Z2449 40) 48) 64)
  have u16 := (R u64 (R u48 (R u40 Z2455 40) 48) 64)
  have u80 := (R (R (R (R (R Z7189 u10 10) u16 16) u21 21) u74 74) u85 85)
  have u110 := (R (R (R (R (R Z7221 u10 10) u21 21) u46 46) u74 74) u85 85)
  have u111 := (R (R (R (R (R Z7222 u10 10) u21 21) u47 47) u74 74) u85 85)
  have u109 := (R u111 (R u110 (R u101 Z2304 101) 110) 111)
  have good : Claims4 f s10858 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z1814,Z3713,(R u65 Z19 65)⟩,⟨(R (R u72 Z402 72) u104 104),(R u108 Z2265 108),Z4372,(R (R u72 Z402 72) u104 104)⟩,⟨(R u116 Z1031 116),Z2781,(R (R Z6754 u10 10) u74 74),(R u116 Z1031 116)⟩,⟨(R u27 Z1404 27),(R u110 Z3203 110),(R (R Z7254 u10 10) u74 74),(R u27 Z1404 27)⟩⟩,⟨⟨(R u1 Z39 1),(R (R u37 Z1888 37) u38 38),Z3818,(R u1 Z39 1)⟩,⟨(R u110 (R u80 Z712 80) 110),Z2541,Z4492,(R u110 (R u80 Z712 80) 110)⟩,⟨Z1140,Z2840,Z6881,Z1140⟩,⟨Z1518,Z3351,(R (R Z7575 u21 21) u85 85),Z1518⟩⟩,⟨⟨(R u65 Z125 65),(R u40 (R u37 Z1962 37) 40),Z4084,(R u65 Z125 65)⟩,⟨(R u80 (R u72 Z820 72) 80),(R (R Z2618 u52 52) u59 59),Z4584,(R u80 (R u72 Z820 72) 80)⟩,⟨(R Z1198 u85 85),(R u57 Z2950 57),Z6992,(R Z1198 u85 85)⟩,⟨(R u27 Z1570 27),Z3508,(R u27 Z1570 27),(R u27 Z1570 27)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z2117,Z4272,(R (R Z269 u8 8) u38 38)⟩,⟨(R u27 Z954 27),(R u116 Z2696 116),(R Z4716 u56 56),(R u27 Z954 27)⟩,⟨(R (R Z1331 u10 10) u25 25),(R u116 (R u108 Z3098 108) 116),(R (R Z7105 u21 21) u85 85),(R (R Z1331 u10 10) u25 25)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3620,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u40 Z1825 40),Z3756,(R u65 Z24 65)⟩,⟨Z565,(R u37 Z2294 37),Z4424,Z565⟩,⟨Z1095,Z2802,Z6796,Z1095⟩,⟨(R u91 Z1427 91),(R u111 Z3251 111),(R (R Z7489 u21 21) u85 85),(R u91 Z1427 91)⟩⟩,⟨⟨(R u65 Z64 65),(R u101 Z1896 101),Z3835,(R u65 Z64 65)⟩,⟨(R u80 Z752 80),Z2560,Z4516,(R u80 Z752 80)⟩,⟨(R Z1144 u85 85),Z2855,Z6899,(R Z1144 u85 85)⟩,⟨Z1535,Z3372,(R (R Z7585 u21 21) u85 85),Z1535⟩⟩,⟨⟨(R u65 Z130 65),(R u111 (R u101 Z1995 101) 111),Z4116,(R u65 Z130 65)⟩,⟨Z883,(R Z2646 u123 123),Z4612,Z883⟩,⟨Z1212,(R u57 Z2955 57),(R (R Z7041 u10 10) u74 74),Z1212⟩,⟨(R u91 Z1592 91),Z3543,(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩,⟨⟨Z300,(R u110 (R u108 Z2155 108) 110),Z4296,Z300⟩,⟨Z1000,(R u37 Z2703 37),Z4732,Z1000⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R u121 Z3132 121),Z7126,(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z1726,Z3639,Z1726,Z1726⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u116 (R u108 Z1852 108) 116),Z3784,(R u65 Z30 65)⟩,⟨(R u108 (R u80 Z609 80) 108),(R (R u110 (R Z2379 u109 109) 110) u112 112),Z4448,(R u108 (R u80 Z609 80) 108)⟩,⟨Z1110,Z2806,(R (R Z6808 u21 21) u85 85),Z1110⟩,⟨(R (R Z1499 u85 85) u89 89),(R u64 (R u48 Z3270 48) 64),Z7503,(R (R Z1499 u85 85) u89 89)⟩⟩,⟨⟨(R u65 Z71 65),(R u101 Z1937 101),Z3861,(R u65 Z71 65)⟩,⟨(R u80 (R u72 Z805 72) 80),(R u116 Z2579 116),(R Z4540 u56 56),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1155,(R u116 Z2892 116),(R (R Z6946 u21 21) u85 85),Z1155⟩,⟨Z1540,Z3380,(R (R Z7595 u21 21) u85 85),Z1540⟩⟩,⟨⟨(R u72 Z186 72),(R u111 (R u101 Z1999 101) 111),Z4184,(R u72 Z186 72)⟩,⟨Z901,(R u116 Z2685 116),Z4644,Z901⟩,⟨(R u72 Z1241 72),(R u121 Z2976 121),(R (R Z7082 u21 21) u85 85),(R u72 Z1241 72)⟩,⟨(R u64 Z1624 64),Z3568,(R u64 Z1624 64),(R u64 Z1624 64)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R u108 Z2198 108),Z4320,(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1011 u52 52),(R u101 Z2738 101),(R (R Z6718 u21 21) u85 85),(R Z1011 u52 52)⟩,⟨(R u27 Z1396 27),(R u121 Z3144 121),(R (R Z7212 u10 10) u74 74),(R u27 Z1396 27)⟩,⟨Z1760,Z3661,Z1760,Z1760⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u108 Z1859 108),Z3810,(R u65 Z34 65)⟩,⟨Z671,(R (R u111 (R Z2430 u109 109) 111) u112 112),Z4464,Z671⟩,⟨Z1132,(R Z2829 u56 56),Z6819,Z1132⟩,⟨Z1505,(R u64 (R u48 Z3283 48) 64),Z7528,Z1505⟩⟩,⟨⟨(R u1 Z101 1),(R u101 Z1941 101),Z3868,(R u1 Z101 1)⟩,⟨(R u80 (R u72 Z811 72) 80),Z2586,Z4568,(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1170 u21 21),(R u121 Z2940 121),(R (R Z6961 u21 21) u85 85),(R Z1170 u21 21)⟩,⟨Z1546,Z3432,Z7649,Z1546⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R u57 Z2070 57),Z4256,(R u101 (R u65 Z227 65) 101)⟩,⟨Z934,(R u116 Z2692 116),Z4692,Z934⟩,⟨(R u72 Z1247 72),(R u121 Z2981 121),(R (R Z7095 u21 21) u85 85),(R u72 Z1247 72)⟩,⟨(R Z1654 u128 128),Z3589,(R Z1654 u128 128),(R Z1654 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R u108 Z2251 108),Z4336,(R u80 (R u72 Z387 72) 80)⟩,⟨(R u116 Z1022 116),(R (R Z2774 u38 38) u56 56),Z6745,(R u116 Z1022 116)⟩,⟨(R u27 Z1400 27),Z3193,(R (R (R (R Z7218 u10 10) u21 21) u74 74) u85 85),(R u27 Z1400 27)⟩,⟨Z1787,Z3691,Z1787,Z1787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1815,Z3716,(R u65 Z20 65)⟩,⟨(R u27 Z518 27),(R (R u108 Z2271 108) u112 112),Z4376,(R u27 Z518 27)⟩,⟨(R u116 Z1033 116),Z2795,(R (R Z6755 u10 10) u74 74),(R u116 Z1033 116)⟩,⟨(R u91 Z1421 91),(R u110 Z3204 110),(R (R Z7255 u10 10) u74 74),(R u91 Z1421 91)⟩⟩,⟨⟨(R u1 Z41 1),(R u101 Z1890 101),Z3820,(R u1 Z41 1)⟩,⟨(R u110 (R u80 Z713 80) 110),Z2547,Z4496,(R u110 (R u80 Z713 80) 110)⟩,⟨Z1141,Z2841,(R (R Z6888 u21 21) u85 85),Z1141⟩,⟨Z1519,Z3352,(R (R Z7576 u21 21) u85 85),Z1519⟩⟩,⟨⟨(R u65 Z126 65),(R u37 Z1970 37),Z4100,(R u65 Z126 65)⟩,⟨(R (R u80 Z826 80) u112 112),(R u116 Z2621 116),Z4588,(R (R u80 Z826 80) u112 112)⟩,⟨Z1201,(R u57 Z2951 57),Z7007,Z1201⟩,⟨(R u91 Z1580 91),Z3512,(R u91 Z1580 91),(R u91 Z1580 91)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R Z2140 u10 10) u44 44) u46 46),Z4276,(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z980 91),(R u116 Z2698 116),(R Z4720 u56 56),(R u91 Z980 91)⟩,⟨Z1351,Z3105,Z7108,Z1351⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3632,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u40 Z1831 40),Z3763,(R u65 Z25 65)⟩,⟨(R (R (R Z588 u10 10) u16 16) u44 44),(R (R u110 (R Z2376 u109 109) 110) u112 112),Z4428,(R (R (R Z588 u10 10) u16 16) u44 44)⟩,⟨Z1107,Z2803,Z6797,Z1107⟩,⟨(R Z1470 u25 25),(R u111 Z3257 111),(R (R Z7491 u21 21) u85 85),(R Z1470 u25 25)⟩⟩,⟨⟨(R u65 Z65 65),(R u101 Z1899 101),Z3854,(R u65 Z65 65)⟩,⟨(R u80 Z758 80),(R Z2563 u52 52),Z4520,(R u80 Z758 80)⟩,⟨(R Z1145 u85 85),Z2858,(R (R Z6903 u10 10) u74 74),(R Z1145 u85 85)⟩,⟨Z1536,Z3373,(R (R Z7586 u21 21) u85 85),Z1536⟩⟩,⟨⟨Z161,(R u101 Z1996 101),Z4150,Z161⟩,⟨Z894,(R u116 Z2678 116),Z4616,Z894⟩,⟨(R (R Z1227 u8 8) u56 56),(R u57 Z2956 57),(R (R Z7044 u10 10) u74 74),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u91 Z1597 91),Z3550,(R u91 Z1597 91),(R u91 Z1597 91)⟩⟩,⟨⟨(R Z322 u8 8),Z2170,(R Z4300 u56 56),(R Z322 u8 8)⟩,⟨Z1001,(R u101 Z2729 101),Z5341,Z1001⟩,⟨(R u91 Z1379 91),(R u121 Z3136 121),Z7143,(R u91 Z1379 91)⟩,⟨(R Z1734 u38 38),Z3641,(R Z1734 u38 38),(R Z1734 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u108 Z1853 108),Z3786,(R u65 Z31 65)⟩,⟨(R u108 (R u80 Z610 80) 108),(R u110 (R Z2380 u109 109) 110),Z4452,(R u108 (R u80 Z610 80) 108)⟩,⟨Z1111,Z2819,(R (R Z6809 u21 21) u85 85),Z1111⟩,⟨Z1500,(R u64 (R u48 Z3274 48) 64),Z7513,Z1500⟩⟩,⟨⟨Z88,(R u101 Z1938 101),Z3862,Z88⟩,⟨(R u80 Z806 80),(R u116 Z2580 116),Z4544,(R u80 Z806 80)⟩,⟨Z1156,(R u116 Z2898 116),Z6948,Z1156⟩,⟨Z1541,Z3382,(R (R Z7602 u21 21) u85 85),Z1541⟩⟩,⟨⟨Z191,(R u101 Z2000 101),(R Z4240 u56 56),Z191⟩,⟨Z930,(R u116 Z2689 116),(R Z4680 u56 56),Z930⟩,⟨(R u72 Z1243 72),(R u121 Z2977 121),Z7086,(R u72 Z1243 72)⟩,⟨(R Z1627 u16 16),Z3572,(R Z1627 u16 16),(R Z1627 u16 16)⟩⟩,⟨⟨(R u72 Z382 72),(R u111 (R u108 Z2201 108) 111),Z4324,(R u72 Z382 72)⟩,⟨(R Z1013 u52 52),(R u101 Z2740 101),(R (R Z6731 u10 10) u74 74),(R Z1013 u52 52)⟩,⟨(R u27 Z1397 27),Z3158,(R (R (R (R Z7215 u10 10) u21 21) u74 74) u85 85),(R u27 Z1397 27)⟩,⟨Z1761,Z3663,Z1761,Z1761⟩⟩⟩,⟨⟨⟨Z35,(R u116 Z1860 116),Z3813,Z35⟩,⟨(R u80 Z699 80),(R (R u111 (R Z2432 u109 109) 111) u112 112),Z4472,(R u80 Z699 80)⟩,⟨Z1134,(R Z2830 u56 56),Z6845,Z1134⟩,⟨Z1506,Z3322,(R (R Z7567 u21 21) u85 85),Z1506⟩⟩,⟨⟨(R u65 Z116 65),Z1958,Z3875,(R u65 Z116 65)⟩,⟨(R u80 (R u72 Z814 72) 80),Z2592,Z4572,(R u80 (R u72 Z814 72) 80)⟩,⟨Z1184,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z6962 u21 21) u85 85),Z1184⟩,⟨Z1551,Z3433,Z7658,Z1551⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R u57 Z2076 57),Z4260,(R u101 (R u65 Z233 65) 101)⟩,⟨Z935,(R u116 Z2693 116),Z4700,Z935⟩,⟨Z1307,(R u121 Z2982 121),(R (R Z7097 u21 21) u85 85),Z1307⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3595,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R u108 Z2252 108),Z4348,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1027,(R (R Z2776 u38 38) u56 56),(R (R Z6750 u10 10) u74 74),Z1027⟩,⟨(R u27 Z1401 27),(R u110 Z3194 110),(R (R (R (R Z7224 u10 10) u21 21) u74 74) u85 85),(R u27 Z1401 27)⟩,⟨Z1788,Z3694,Z1788,Z1788⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1818,Z3721,(R u65 Z21 65)⟩,⟨(R u27 Z522 27),(R (R u108 Z2274 108) u112 112),Z4384,(R u27 Z522 27)⟩,⟨(R u116 Z1034 116),Z2800,(R (R Z6761 u10 10) u74 74),(R u116 Z1034 116)⟩,⟨(R u91 Z1424 91),(R Z3206 u128 128),(R (R Z7262 u10 10) u74 74),(R u91 Z1424 91)⟩⟩,⟨⟨(R u1 Z42 1),(R u101 Z1892 101),Z3824,(R u1 Z42 1)⟩,⟨Z724,Z2551,Z4504,Z724⟩,⟨(R Z1142 u85 85),Z2850,Z6892,(R Z1142 u85 85)⟩,⟨Z1527,Z3353,(R (R Z7578 u21 21) u85 85),Z1527⟩⟩,⟨⟨(R u65 Z127 65),(R u37 Z1971 37),(R Z4108 u56 56),(R u65 Z127 65)⟩,⟨(R u65 Z859 65),(R u116 Z2626 116),Z4600,(R u65 Z859 65)⟩,⟨Z1202,(R u57 Z2953 57),(R (R Z7039 u10 10) u74 74),Z1202⟩,⟨(R u91 Z1584 91),Z3514,(R u91 Z1584 91),(R u91 Z1584 91)⟩⟩,⟨⟨(R u72 Z289 72),(R u110 (R u108 Z2144 108) 110),Z4280,(R u72 Z289 72)⟩,⟨Z989,(R u116 Z2699 116),Z4724,Z989⟩,⟨(R (R Z1356 u74 74) u89 89),(R u57 Z3111 57),Z7115,(R (R Z1356 u74 74) u89 89)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3633,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u108 Z1846 108),Z3775,(R u65 Z26 65)⟩,⟨(R (R Z590 u16 16) u44 44),(R (R u110 (R Z2377 u109 109) 110) u112 112),Z4432,(R (R Z590 u16 16) u44 44)⟩,⟨Z1108,Z2804,(R (R Z6806 u21 21) u85 85),Z1108⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z3259 u123 123) u128 128),(R (R Z7498 u21 21) u85 85),(R (R Z1495 u85 85) u89 89)⟩⟩,⟨⟨(R u65 Z67 65),(R (R u101 Z1904 101) u109 109),Z3858,(R u65 Z67 65)⟩,⟨(R u111 (R u80 Z759 80) 111),(R u116 Z2570 116),Z4532,(R u111 (R u80 Z759 80) 111)⟩,⟨Z1148,(R u116 Z2886 116),(R (R (R (R Z6904 u10 10) u21 21) u74 74) u85 85),Z1148⟩,⟨Z1538,Z3375,(R (R Z7588 u21 21) u85 85),Z1538⟩⟩,⟨⟨(R Z163 u8 8),(R u101 Z1997 101),Z4152,(R Z163 u8 8)⟩,⟨Z896,(R u116 Z2679 116),Z4620,Z896⟩,⟨Z1228,(R u121 Z2973 121),(R (R Z7050 u10 10) u74 74),Z1228⟩,⟨(R u91 Z1598 91),Z3563,(R u91 Z1598 91),(R u91 Z1598 91)⟩⟩,⟨⟨(R Z323 u8 8),(R (R (R Z2193 u44 44) u47 47) u59 59),Z4304,(R Z323 u8 8)⟩,⟨Z1003,(R u101 Z2732 101),(R Z5713 u56 56),Z1003⟩,⟨(R u91 Z1387 91),(R u121 Z3138 121),(R (R (R (R Z7202 u10 10) u21 21) u74 74) u85 85),(R u91 Z1387 91)⟩,⟨(R Z1735 u38 38),Z3642,(R Z1735 u38 38),(R Z1735 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u116 Z1854 116),Z3789,(R u65 Z32 65)⟩,⟨Z621,(R u111 Z2427 111),(R Z4456 u56 56),Z621⟩,⟨Z1112,Z2824,(R (R Z6815 u21 21) u85 85),Z1112⟩,⟨Z1501,(R u64 (R u48 Z3276 48) 64),Z7520,Z1501⟩⟩,⟨⟨(R u1 Z89 1),(R u110 (R u101 Z1939 101) 110),Z3863,(R u1 Z89 1)⟩,⟨(R u80 (R u72 Z808 72) 80),(R u116 Z2581 116),Z4548,(R u80 (R u72 Z808 72) 80)⟩,⟨Z1158,(R (R Z2909 u104 104) u128 128),Z6950,Z1158⟩,⟨Z1542,Z3388,(R (R Z7603 u21 21) u85 85),Z1542⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),Z4244,(R u37 (R u1 Z201 1) 37)⟩,⟨Z932,(R u116 Z2690 116),Z4684,Z932⟩,⟨(R u72 Z1244 72),(R u121 Z2978 121),Z7092,(R u72 Z1244 72)⟩,⟨(R u80 Z1644 80),Z3575,(R u80 Z1644 80),(R u80 Z1644 80)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R u111 (R u108 Z2203 108) 111),Z4328,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1018,Z2753,(R (R Z6735 u21 21) u85 85),Z1018⟩,⟨(R u27 Z1398 27),(R u64 Z3173 64),(R (R (R (R Z7216 u10 10) u21 21) u74 74) u85 85),(R u27 Z1398 27)⟩,⟨Z1762,Z3689,Z1762,Z1762⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u116 (R u108 Z1864 108) 116),Z3816,(R u1 Z36 1)⟩,⟨(R u110 (R u80 Z701 80) 110),(R u57 Z2490 57),Z4476,(R u110 (R u80 Z701 80) 110)⟩,⟨Z1136,Z2834,Z6853,Z1136⟩,⟨Z1507,Z3337,(R (R Z7568 u21 21) u85 85),Z1507⟩⟩,⟨⟨(R u65 Z117 65),(R u40 (R u37 Z1959 37) 40),Z3881,(R u65 Z117 65)⟩,⟨(R u80 Z815 80),Z2594,(R Z4576 u56 56),(R u80 Z815 80)⟩,⟨Z1193,Z2946,(R (R Z6968 u21 21) u85 85),Z1193⟩,⟨(R u27 Z1554 27),Z3437,(R u27 Z1554 27),(R u27 Z1554 27)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R u121 Z2093 121),Z4264,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z941 27),(R u116 Z2694 116),Z4704,(R u27 Z941 27)⟩,⟨(R Z1329 u25 25),(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R Z7098 u21 21) u85 85),(R Z1329 u25 25)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3613,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R u108 Z2259 108),(R Z4356 u56 56),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u116 Z1028 116),(R (R Z2777 u38 38) u56 56),(R (R (R (R Z6751 u10 10) u21 21) u74 74) u85 85),(R u116 Z1028 116)⟩,⟨(R u27 Z1402 27),(R u110 Z3201 110),(R (R (R (R Z7225 u10 10) u21 21) u74 74) u85 85),(R u27 Z1402 27)⟩,⟨Z1812,Z3696,Z1812,Z1812⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u40 Z1819 40),Z3724,(R u65 Z23 65)⟩,⟨(R u27 Z531 27),(R (R u108 Z2275 108) u112 112),Z4404,(R u27 Z531 27)⟩,⟨Z1036,Z2801,Z6770,Z1036⟩,⟨(R u91 Z1425 91),Z3211,(R (R Z7290 u10 10) u74 74),(R u91 Z1425 91)⟩⟩,⟨⟨(R u1 Z45 1),(R u101 Z1894 101),Z3830,(R u1 Z45 1)⟩,⟨(R (R Z747 u16 16) u47 47),Z2558,Z4508,(R (R Z747 u16 16) u47 47)⟩,⟨(R Z1143 u85 85),Z2853,Z6898,(R Z1143 u85 85)⟩,⟨Z1530,Z3359,(R (R Z7579 u21 21) u85 85),Z1530⟩⟩,⟨⟨(R u65 Z129 65),(R u37 Z1974 37),Z4112,(R u65 Z129 65)⟩,⟨(R u65 Z866 65),(R u116 Z2630 116),(R Z4608 u56 56),(R u65 Z866 65)⟩,⟨Z1206,(R u57 Z2954 57),(R (R (R (R Z7040 u10 10) u21 21) u74 74) u85 85),Z1206⟩,⟨(R u91 Z1586 91),Z3539,(R u91 Z1586 91),(R u91 Z1586 91)⟩⟩,⟨⟨Z298,(R u110 (R u108 Z2154 108) 110),Z4292,Z298⟩,⟨Z992,Z2700,Z4728,Z992⟩,⟨(R (R Z1357 u74 74) u89 89),(R u57 Z3112 57),Z7119,(R (R Z1357 u74 74) u89 89)⟩,⟨Z1712,Z3635,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u116 Z1847 116),Z3780,(R u65 Z27 65)⟩,⟨(R u108 (R u80 Z598 80) 108),(R (R u110 (R Z2378 u109 109) 110) u112 112),Z4436,(R u108 (R u80 Z598 80) 108)⟩,⟨Z1109,Z2805,(R (R Z6807 u21 21) u85 85),Z1109⟩,⟨(R Z1496 u89 89),(R u64 (R u48 Z3267 48) 64),Z7502,(R Z1496 u89 89)⟩⟩,⟨⟨(R u65 Z68 65),(R u110 (R u101 Z1936 101) 110),Z3859,(R u65 Z68 65)⟩,⟨(R u111 (R u80 Z760 80) 111),(R u116 Z2571 116),Z4536,(R u111 (R u80 Z760 80) 111)⟩,⟨Z1154,Z2889,(R (R Z6908 u10 10) u74 74),Z1154⟩,⟨Z1539,Z3378,(R (R Z7594 u21 21) u85 85),Z1539⟩⟩,⟨⟨(R Z164 u8 8),(R u111 (R u101 Z1998 101) 111),Z4180,(R Z164 u8 8)⟩,⟨Z898,(R u116 Z2684 116),Z4640,Z898⟩,⟨Z1236,(R u121 Z2975 121),(R (R Z7051 u10 10) u74 74),Z1236⟩,⟨Z1606,Z3564,Z1606,Z1606⟩⟩,⟨⟨Z352,(R u111 (R u108 Z2197 108) 111),Z4308,Z352⟩,⟨Z1006,(R u101 Z2734 101),(R (R Z6714 u10 10) u74 74),Z1006⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u121 Z3142 121),(R (R Z7203 u10 10) u74 74),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z1759,Z3645,Z1759,Z1759⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u116 (R u108 Z1858 108) 116),Z3792,(R u65 Z33 65)⟩,⟨(R Z666 u109 109),(R (R u111 (R Z2429 u109 109) 111) u112 112),Z4460,(R Z666 u109 109)⟩,⟨Z1114,(R Z2827 u56 56),(R (R Z6816 u21 21) u85 85),Z1114⟩,⟨Z1502,(R u64 (R u48 Z3280 48) 64),Z7522,Z1502⟩⟩,⟨⟨(R u1 Z92 1),(R u110 (R u101 Z1940 101) 110),Z3866,(R u1 Z92 1)⟩,⟨(R u80 Z809 80),(R u116 Z2583 116),Z4552,(R u80 Z809 80)⟩,⟨Z1168,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z6959 u21 21) u85 85),Z1168⟩,⟨Z1543,Z3390,Z7634,Z1543⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R u57 Z2067 57),Z4248,(R u37 (R u1 Z207 1) 37)⟩,⟨Z933,(R u116 Z2691 116),Z4688,Z933⟩,⟨Z1245,(R u121 Z2979 121),Z7093,Z1245⟩,⟨(R u80 Z1646 80),Z3579,(R u80 Z1646 80),(R u80 Z1646 80)⟩⟩,⟨⟨(R u72 Z385 72),(R u108 Z2205 108),Z4332,(R u72 Z385 72)⟩,⟨(R u116 Z1019 116),Z2760,Z6736,(R u116 Z1019 116)⟩,⟨(R u27 Z1399 27),(R u110 Z3192 110),(R (R (R (R Z7217 u10 10) u21 21) u74 74) u85 85),(R u27 Z1399 27)⟩,⟨Z1765,Z3690,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u37 Z1880 37),Z3817,(R u1 Z38 1)⟩,⟨(R u80 Z711 80),Z2537,Z4480,(R u80 Z711 80)⟩,⟨Z1139,Z2837,Z6854,Z1139⟩,⟨Z1511,Z3341,(R (R Z7569 u21 21) u85 85),Z1511⟩⟩,⟨⟨(R u65 Z118 65),(R u40 (R u37 Z1961 37) 40),Z4080,(R u65 Z118 65)⟩,⟨(R u80 (R u72 Z817 72) 80),(R (R Z2616 u52 52) u59 59),Z4580,(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1197 u85 85),(R u57 Z2948 57),(R (R Z6969 u21 21) u85 85),(R Z1197 u85 85)⟩,⟨(R u27 Z1565 27),Z3465,(R u27 Z1565 27),(R u27 Z1565 27)⟩⟩,⟨⟨Z247,(R Z2112 u109 109),Z4268,Z247⟩,⟨(R u27 Z945 27),(R u116 Z2695 116),(R Z4712 u56 56),(R u27 Z945 27)⟩,⟨(R (R Z1330 u10 10) u25 25),(R u116 (R u108 Z3092 108) 116),(R (R Z7104 u21 21) u85 85),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3615,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R u108 Z2263 108),Z4364,(R u80 (R u72 Z396 72) 80)⟩,⟨(R u116 Z1030 116),(R (R Z2779 u38 38) u56 56),(R (R Z6752 u10 10) u74 74),(R u116 Z1030 116)⟩,⟨(R u27 Z1403 27),Z3202,(R (R Z7235 u10 10) u74 74),(R u27 Z1403 27)⟩,⟨Z1813,Z3708,Z1813,Z1813⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10858 ok10858)
