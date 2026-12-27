import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s34640 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 57349) (lf 57349)) (node (lf 92919941079177) (lf 1035935128356700206) (lf 92919941079177) (lf 92919941079177)) (node (lf 647235) (lf 1144030863249358932) (lf 647235) (lf 647235)) (node (lf 132507057823949) (lf 1117009269243183188) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 110511187435657) (lf 3539327) (lf 110511187435657) (lf 110511187435657)) (node (lf 132504104607913) (lf 131954281373760) (lf 132504104607913) (lf 132504104607913)) (node (lf 121510330785941) (lf 9297969746852769595420) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443547861) (lf 5682263782215928414216) (lf 16443547861) (lf 16443547861))) (node (node (lf 5838725143) (lf 1116976279800709144) (lf 5838725143) (lf 5838725143)) (node (lf 105016045559963) (lf 1117015865977405536) (lf 105016045559963) (lf 105016045559963)) (node (lf 16846151899) (lf 109962437427240) (lf 16846151899) (lf 16846151899)) (node (lf 14093889002893577404510) (lf 103365904662576) (lf 14093889002893577404510) (lf 14093889002893577404510))) (node (node (lf 10551960982613777367054) (lf 783718703467708456) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819226783) (lf 837761899331797032) (lf 12819226783) (lf 12819226783)) (node (lf 7181475939) (lf 1026937269984591916) (lf 7181475939) (lf 7181475939)) (node (lf 3162383) (lf 8117414150532183326740) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204363) (lf 3178845) (lf 1204363) (lf 1204363)) (node (lf 1342130966965370924) (lf 954870335466537012) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1925339) (lf 138554572406908) (lf 1925339) (lf 1925339)) (node (lf 140203907735783) (lf 1144040762612105318) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113811198828687) (lf 98965710725172) (lf 113811198828687) (lf 113811198828687)) (node (lf 103916265447589) (lf 126457260105830) (lf 103916265447589) (lf 103916265447589)) (node (lf 1540282755446259734) (lf 1026930676673052700) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 8523833403) (lf 90169483231246) (lf 8523833403) (lf 8523833403))) (node (node (lf 1261038683667218452) (lf 878304192388087836) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 68723570860085) (lf 1117019160754192486) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218715) (lf 954873083440300072) (lf 139103322218715) (lf 139103322218715)) (node (lf 1148555359906676926) (lf 130855037943876) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 11208532131) (lf 1026913083346157608) (lf 11208532131) (lf 11208532131)) (node (lf 141300197728433) (lf 116557896908844) (lf 141300197728433) (lf 141300197728433)) (node (lf 125909316706469) (lf 131956831207468) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522847) (lf 107763951239216) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074183301) (lf 3260781) (lf 11074183301) (lf 11074183301)) (node (lf 3154436111) (lf 1144021519816441908) (lf 3154436111) (lf 3154436111)) (node (lf 7449862223) (lf 900812294920142876) (lf 7449862223) (lf 7449862223)) (node (lf 1153054011731837104) (lf 1117024664016584800) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10403094675) (lf 126456924602470) (lf 10403094675) (lf 10403094675)) (node (lf 1515687) (lf 1026937276360065108) (lf 1515687) (lf 1515687)) (node (lf 15101255833) (lf 1080987066340999196) (lf 15101255833) (lf 15101255833)) (node (lf 68727329366109) (lf 108861583835156) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10404369013426501148690) (lf 1116999920441557020) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 139101174472891) (lf 1144052853146370172) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825498701855) (lf 9298194933431208296488) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358969585) (lf 140753461313646) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 99517145063557) (lf 107215269134380) (lf 99517145063557) (lf 99517145063557)) (node (lf 1459221260487139394) (lf 837768496401563700) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 131407143526599) (lf 1008916279774150708) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391797) (lf 122059079008326) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355901063) (lf 3473785) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664227982) (lf 1116999922454822970) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6107619411) (lf 1026906483658686492) (lf 6107619411) (lf 6107619411)) (node (lf 8121131109) (lf 78074452492296) (lf 8121131109) (lf 8121131109))) (node (node (lf 117108525670547) (lf 878300893584719896) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120639513) (lf 131955757768790) (lf 8120639513) (lf 8120639513)) (node (lf 1117015867253227672) (lf 9372080982320913285148) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 141304224719037) (lf 1605700) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51131384569877) (lf 1008893187278503966) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362592303) (lf 1026906486611935260) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918371161194654) (lf 1116994970222805036) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9482770506747171700960) (lf 84672327663636) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 11342766215) (lf 138551552344108) (lf 11342766215) (lf 11342766215)) (node (lf 127007486189767) (lf 131954281414720) (lf 127007486189767) (lf 127007486189767)) (node (lf 909419) (lf 1117024661466447930) (lf 909419) (lf 909419)) (node (lf 3408193) (lf 8117459212916736180292) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155655) (lf 3260753) (lf 155655) (lf 155655)) (node (lf 101716168319113) (lf 1116999921649516590) (lf 101716168319113) (lf 101716168319113)) (node (lf 1486246157188972610) (lf 1026943870007279712) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1135039063399416036) (lf 1035951073020133472) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7379382255801213173892) (lf 107212585435160) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1080969475564880040) (lf 1135012668542779456) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14832803989) (lf 8412553052910864777244) (lf 14832803989) (lf 14832803989)) (node (lf 2039929) (lf 103363220307976) (lf 2039929) (lf 2039929))) (node (node (lf 14429659287) (lf 1143997877564981272) (lf 14429659287) (lf 14429659287)) (node (lf 104466222637210) (lf 1144037463741677664) (lf 104466222637210) (lf 104466222637210)) (node (lf 9224371956933029675162) (lf 1035920280117411880) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304358985967) (lf 122057602613296) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 122606218076303) (lf 837761898996252712) (lf 122606218076303) (lf 122606218076303)) (node (lf 70922862567473) (lf 1008898685172187176) (lf 70922862567473) (lf 70922862567473)) (node (lf 15504007331) (lf 1144030862041055276) (lf 15504007331) (lf 15504007331)) (node (lf 3293461) (lf 103364428267546) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3162463) (lf 1597587) (lf 1597587)) (node (lf 7315267629) (lf 1008913530995081268) (lf 7315267629) (lf 7315267629)) (node (lf 14832738501) (lf 1144052853481914492) (lf 14832738501) (lf 14832738501)) (node (lf 140203773452495) (lf 1135043458961997944) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7600842271574581174410) (lf 105562781081664) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 134702859460757) (lf 136352864755832) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967038103) (lf 1135017067730141212) (lf 14967038103) (lf 14967038103)) (node (lf 16980598971) (lf 108861181181966) (lf 16980598971) (lf 16980598971))) (node (node (lf 84122774184073) (lf 109964250284060) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738221977645) (lf 1144040758518464614) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103053717661) (lf 131954818482216) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023841345) (lf 129755660517446) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1351717) (lf 131954482937896) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 126453501706284) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 134705543946405) (lf 1135043453861691436) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326245) (lf 107764756545596) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1006706695) (lf 1006706695)) (node (lf 97318524477583) (lf 109964250529850) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040714439) (lf 8486258964412544385052) (lf 16040714439) (lf 16040714439)) (node (lf 958547) (lf 9372063005305799114848) (lf 958547) (lf 958547))) (node (node (lf 14161240211) (lf 136352529252472) (lf 14161240211) (lf 14161240211)) (node (lf 1368215) (lf 131955624009812) (lf 1368215) (lf 1368215)) (node (lf 15101239497) (lf 8486529180390187106332) (lf 15101239497) (lf 15101239497)) (node (lf 114852675792889672658288700) (lf 140747421515796) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120409073885339) (lf 1144021518205829148) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115557138589) (lf 131951597060120) (lf 106115557138589) (lf 106115557138589)) (node (lf 105784551419033653416149022) (lf 1144046258022760488) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358904001) (lf 96766553096206) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 810740302977712260) (lf 116561319460908) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 125907840344261) (lf 131953476108340) (lf 125907840344261) (lf 125907840344261)) (node (lf 127008761233574) (lf 8265006138411358617658) (lf 127008761233574) (lf 127008761233574)) (node (lf 3359031) (lf 140752253354076) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1188963496369373188) (lf 3219847) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 35737416622121) (lf 109964048818240) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698602707) (lf 1134992876326191132) (lf 14698602707) (lf 14698602707)) (node (lf 8389566549) (lf 96766150443016) (lf 8389566549) (lf 8389566549))) (node (node (lf 99516071190661) (lf 109964250251288) (lf 99516071190661) (lf 99516071190661)) (node (lf 16711622837) (lf 1135024763170685014) (lf 16711622837) (lf 16711622837)) (node (lf 6376104027) (lf 963857187447603230) (lf 6376104027) (lf 6376104027)) (node (lf 139104664527069) (lf 1933420) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121508719730843) (lf 1035914785042776094) (lf 121508719730843) (lf 121508719730843)) (node (lf 4228341791) (lf 1134992877669023772) (lf 4228341791) (lf 4228341791)) (node (lf 1843297) (lf 1116998268757737516) (lf 1843297) (lf 1843297)) (node (lf 9482770504547611443392) (lf 103364025614356) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 11745419399) (lf 864786795295408174) (lf 11745419399) (lf 11745419399)) (node (lf 127007083520135) (lf 116561655496788) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040943843) (lf 9150593972437638709312) (lf 16040943843) (lf 16040943843)) (node (lf 3178821) (lf 8781650087062056714310) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 1138821) (lf 1138821)) (node (lf 792726454291169416) (lf 1144021519413788718) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1925325) (lf 1144037460319125600) (lf 1925325) (lf 1925325)) (node (lf 1135039063399366860) (lf 1144037464077221984) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 7379454317793767399556) (lf 107212988088350) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1080969475564830864) (lf 116561655455828) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 134705007206597) (lf 9297996768450533867548) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249018041) (lf 6936714436824497684488) (lf 17249018041) (lf 17249018041))) (node (node (lf 14429708439) (lf 878294296783290396) (lf 14429708439) (lf 14429708439)) (node (lf 137451705688218) (lf 131956697751652) (lf 137451705688218) (lf 137451705688218)) (node (lf 68725987057749) (lf 7084360464600666636328) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304358756543) (lf 108864268189756) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 855771350710796430) (lf 109962438205480) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11806492703664705601584) (lf 1116985076229275688) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 6778806341) (lf 1144031961552699436) (lf 6778806341) (lf 6778806341)) (node (lf 3490073) (lf 8191201130125690634266) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416805) (lf 1035935128759353396) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695823) (lf 1144024266716463128) (lf 1695823) (lf 1695823)) (node (lf 9372026984762365821102) (lf 1080989269122383956) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 9731948680) (lf 13423370384) (lf 9731948680) (lf 9731948680)) (node (lf 1098981675520925844) (lf 139651399639166) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 122609976533143) (lf 1080980469271134236) (lf 122609976533143) (lf 122609976533143)) (node (lf 16846250171) (lf 130851414065166) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268876937) (lf 1008892087766876188) (lf 10268876937) (lf 10268876937)) (node (lf 68723839311917) (lf 138554572365948) (lf 68723839311917) (lf 68723839311917)) (node (lf 9298167940976811278492) (lf 8265096200508301541416) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889590881) (lf 129757136912476) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 55528894308389) (lf 1135014319756378152) (lf 55528894308389) (lf 55528894308389)) (node (lf 1597507) (lf 139647641436204) (lf 1597507) (lf 1597507)) (node (lf 1099004218327990436) (lf 131954818531374) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3309867) (lf 130854501072956) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764852231) (lf 3391859) (lf 4764852231) (lf 4764852231)) (node (lf 131403519221903) (lf 1008908580441292858) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040714383) (lf 9371702679952213475356) (lf 16040714383) (lf 16040714383)) (node (lf 2007267) (lf 9298194966416557129828) (lf 2007267) (lf 2007267))) (node (node (lf 46731190542357) (lf 139651064135806) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639465) (lf 1135023667417153620) (lf 3825639465) (lf 3825639465)) (node (lf 14295834777) (lf 1080990364875931676) (lf 14295834777) (lf 14295834777)) (node (lf 141304224768237) (lf 107762474844186) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 8043492070650799079562) (lf 810734803673841694) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 864795044787683484) (lf 783712106733486108) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 123710025162911) (lf 837768490630152236) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224751809) (lf 122055320911886) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1026919682161262724) (lf 125357412614188) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7822338331541218279556) (lf 954865385248292922) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913040425) (lf 131954818629690) (lf 6913040425) (lf 6913040425)) (node (lf 3522871) (lf 8117360116132747804708) (lf 3522871) (lf 3522871)))) (node (node (node (lf 84122371432583) (lf 3441021) (lf 84122371432583) (lf 84122371432583)) (node (lf 1369129474381414440) (lf 963875882702389312) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1744981) (lf 1080959578549895196) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 122054918258696) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822122132367603810436) (lf 1008889888743620632) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416524441) (lf 1026943869671735392) (lf 12416524441) (lf 12416524441)) (node (lf 6376087579) (lf 1144001175226777630) (lf 6376087579) (lf 6376087579)) (node (lf 9445872513900345131228) (lf 103365099356196) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 120958896808090) (lf 1116979578335592478) (lf 120958896808090) (lf 120958896808090)) (node (lf 8523341855) (lf 109961767157790) (lf 8523341855) (lf 8523341855)) (node (lf 8657838173) (lf 125357748158508) (lf 8657838173) (lf 8657838173)) (node (lf 3449251) (lf 129752305074196) (lf 3449251) (lf 3449251))) (node (node (lf 1384489) (lf 954858787842981934) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 16107765904) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1639378441399517284) (lf 1135039060378615872) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3293509)))) (node (node (node (node (lf 1138823) (lf 3408215) (lf 1138823) (lf 1138823)) (node (lf 3959808045) (lf 878307492533633076) (lf 3959808045) (lf 3959808045)) (node (lf 1925327) (lf 131956831551590) (lf 1925327) (lf 1925327)) (node (lf 13503516619794991923246) (lf 1135032463845720164) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1216014782356905990) (lf 13087408172) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 33538661720085) (lf 123158725222496) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003002017000365523092) (lf 9298023790048298139676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615723) (lf 8191345235418162102280) (lf 8389615723) (lf 8389615723))) (node (node (lf 13745439023113) (lf 878297595318222876) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738222026781) (lf 1135032463510175844) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492374438441861204) (lf 8265006128515753967656) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153061709118554334) (lf 108864805060676) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 999903581552427150) (lf 963862688562855976) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 141300197744829) (lf 98965710602284) (lf 141300197744829) (lf 141300197744829)) (node (lf 6778560549) (lf 1144037459110920236) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 107763145932836) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3309929) (lf 4630814725) (lf 4630814725)) (node (lf 4228259887) (lf 1116999922052169780) (lf 4228259887) (lf 4228259887)) (node (lf 647183) (lf 9371657643955939688476) (lf 647183) (lf 647183)) (node (lf 141303419363505) (lf 1080990368768245846) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11812348040) (lf 123154967126112) (lf 11812348040) (lf 11812348040)) (node (lf 466967) (lf 963886881576763476) (lf 466967) (lf 466967)) (node (lf 16711868629) (lf 1080981568782778396) (lf 16711868629) (lf 16711868629)) (node (lf 70926889607261) (lf 90169885884436) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 1269787) (lf 1035913685531148316) (lf 1269787) (lf 1269787)) (node (lf 68723570810909) (lf 1135043454868357240) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690034775) (lf 1080987067146305576) (lf 53332690034775) (lf 53332690034775)) (node (lf 14167680481138641207360) (lf 130856782774366) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 88255274414894044026257412) (lf 98965375057964) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 131953073455150) (lf 1630403) (lf 1630403)) (node (lf 6913024071) (lf 7084387492795500675124) (lf 6913024071) (lf 6913024071)) (node (lf 3211569) (lf 122058944790596) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355786375) (lf 3375481) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176731410598) (lf 1035930178205564986) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 22549364814) (lf 864776894657429532) (lf 22549364814) (lf 22549364814)) (node (lf 1859795) (lf 1144046262183510118) (lf 1859795) (lf 1859795))) (node (node (lf 83418980840616371454885892) (lf 878294296514854936) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543129) (lf 1008923977362178134) (lf 4362543129) (lf 4362543129)) (node (lf 16711950489) (lf 1135039057962696732) (lf 16711950489) (lf 16711950489)) (node (lf 139105067180221) (lf 140747824168986) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1286173) (lf 109964250300446) (lf 1286173) (lf 1286173)) (node (lf 1135011022429913244) (lf 109961632940060) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 140202699612319) (lf 864793387331960876) (lf 140202699612319) (lf 140202699612319)) (node (lf 141303956250849) (lf 8707601871202370748430) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 6912548903) (lf 16107724844) (lf 6912548903) (lf 6912548903)) (node (lf 1630279) (lf 1116994971833925690) (lf 1630279) (lf 1630279)) (node (lf 197920146882600) (lf 8486529196882861523002) (lf 197920146882600) (lf 197920146882600)) (node (lf 3506491) (lf 7305793448880598712356) (lf 3506491) (lf 3506491)))) (node (node (node (lf 92919001325701) (lf 3383707) (lf 92919001325701) (lf 92919001325701)) (node (lf 106114751783057) (lf 1026926277485690944) (lf 106114751783057) (lf 106114751783057)) (node (lf 12544308438262509764628) (lf 6862999529118679597084) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712114357) (lf 78074452492296) (lf 16712114357) (lf 16712114357))) (node (node (lf 7822230220957885309060) (lf 1035911486507892760) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1531963) (lf 131956428857440) (lf 1531963) (lf 1531963)) (node (lf 14832853203) (lf 1135039058096914462) (lf 14832853203) (lf 14832853203)) (node (lf 9335178535360133824700) (lf 122056797306916) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 17044242358287) (lf 1144001176099864606) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114341567) (lf 1134993977180651550) (lf 17114341567) (lf 17114341567)) (node (lf 17248821469) (lf 138551887888428) (lf 17248821469) (lf 17248821469)) (node (lf 3178761) (lf 8117306064141126238228) (lf 3178761) (lf 3178761))) (node (node (lf 2751766537) (lf 1008913530592428078) (lf 2751766537) (lf 2751766537)) (node (lf 110514274869385) (lf 1008922874427998292) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057873125) (lf 9372081002112122585152) (lf 132507057873125) (lf 132507057873125)) (lf 3162443))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 155653) (lf 155653)) (node (lf 97318121824393) (lf 131953073414190) (lf 97318121824393) (lf 97318121824393)) (node (lf 745551) (lf 1008923973939626070) (lf 745551) (lf 745551)) (node (lf 139104396091597) (lf 1135023667752697940) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 110512261177481) (lf 3309953) (lf 110512261177481) (lf 110512261177481)) (node (lf 132503030800529) (lf 131954483134528) (lf 132503030800529) (lf 132503030800529)) (node (lf 117112149942421) (lf 7084387479601361141788) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547829) (lf 81372987424776) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893331) (lf 1116999920173121560) (lf 10268893331) (lf 10268893331)) (node (lf 138001528627387) (lf 1135030260728823904) (lf 138001528627387) (lf 138001528627387)) (node (lf 14967070875) (lf 954855485616783400) (lf 14967070875) (lf 14967070875)) (node (lf 14093889002893577404478) (lf 107763951239216) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 87421577519247) (lf 878297596123529256) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325167) (lf 109962438246440) (lf 17114325167) (lf 17114325167)) (node (lf 15504023779) (lf 131955623100460) (lf 15504023779) (lf 15504023779)) (node (lf 3244303) (lf 8117459186528457113620) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3195229) (lf 1335435) (lf 1335435)) (node (lf 1342130966965354530) (lf 963869285632622644) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1794187) (lf 139654084034686) (lf 1794187) (lf 1794187)) (node (lf 132507192058063) (lf 136355549610104) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 6420178585566483398790) (lf 107214464483380) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973625493) (lf 126457260564582) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038163) (lf 1035937875927810076) (lf 14967038163) (lf 14967038163)) (node (lf 17114833147) (lf 96766553096206) (lf 17114833147) (lf 17114833147))) (node (node (lf 10330428896601853558792) (lf 864776899690758172) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064438813) (lf 1117019164512288870) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218709) (lf 1008916278968844328) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105473) (lf 140750642741316) (lf 2105473) (lf 2105473))) (node (node (lf 15235063971) (lf 1026927928699289640) (lf 15235063971) (lf 15235063971)) (node (lf 141300197695665) (lf 117657408553004) (lf 141300197695665) (lf 141300197695665)) (node (lf 134706081079493) (lf 136355548954668) (lf 134706081079493) (lf 134706081079493)) (node (lf 3178789) (lf 120958090969136) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3309933) (lf 13221666949) (lf 13221666949)) (node (lf 4228243471) (lf 864793392365174842) (lf 4228243471) (lf 4228243471)) (node (lf 6375989263) (lf 7822176177757792567324) (lf 6375989263) (lf 6375989263)) (node (lf 140753663541424) (lf 1135039062526099552) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 14161191059) (lf 16107307147) (lf 14161191059) (lf 14161191059)) (node (lf 1515671) (lf 1035944471856726100) (lf 1515671) (lf 1515671)) (node (lf 16711868617) (lf 9150593952646429409308) (lf 16711868617) (lf 16711868617)) (node (lf 68726792364093) (lf 120956211920916) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 87421711769747) (lf 1134992877333479452) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916399665309) (lf 1144052856904466556) (lf 103916399665309) (lf 103916399665309)) (node (lf 52232909938719) (lf 9371981909726180720680) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304358969569) (lf 81373390077966) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 125906229469349) (lf 13422911532) (lf 125906229469349) (lf 125906229469349)) (node (lf 1459212463387459588) (lf 864790094165835828) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 131407143297191) (lf 1144024268595511348) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424565) (lf 122060555403356) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13356032135) (lf 3506553) (lf 13356032135) (lf 13356032135)) (node (lf 1450033) (lf 1135009370007896122) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 1035913683047645212) (lf 14430150867) (lf 14430150867)) (node (lf 8121131093) (lf 81372987424776) (lf 8121131093) (lf 8121131093))) (node (node (lf 117110136283283) (lf 864774700667502616) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526453) (lf 131955758227542) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867253129368) (lf 756691601769955358) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 141304224653533) (lf 1622086) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1279072875734867994) (lf 1008913529518686238) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 4362592287) (lf 1035913685866692636) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918371161129118) (lf 1135009369000722476) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9482770506747171700928) (lf 8117261028144852451348) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 15503532199) (lf 139647305891884) (lf 15503532199) (lf 15503532199)) (node (lf 113812943986823) (lf 1116998270368809024) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040960235) (lf 1135039059975962682) (lf 16040960235) (lf 16040960235)) (node (lf 3440961) (lf 8707854102468317904964) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286727) (lf 3293521) (lf 286727) (lf 286727)) (node (lf 101716705222793) (lf 1135002772938129454) (lf 101716705222793) (lf 101716705222793)) (node (lf 1695949) (lf 131956428898400) (lf 1695949) (lf 1695949)) (node (lf 1080994218402152652) (lf 131956429357152) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7379454313395251101828) (lf 85771571781660) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1080961229026295952) (lf 1135014321366990912) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16443416773) (lf 8486340029205837201436) (lf 16443416773) (lf 16443416773)) (node (lf 1693423836756607032) (lf 122054918258696) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 10671546515) (lf 1144021517937393688) (lf 10671546515) (lf 10671546515)) (node (lf 137451705696443) (lf 1035953267949748324) (lf 137451705696443) (lf 137451705696443)) (node (lf 1810525) (lf 131952669982760) (lf 1810525) (lf 1810525)) (node (lf 141304358985951) (lf 129754184122416) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 122608365592731) (lf 878304193193394216) (lf 122608365592731) (lf 122608365592731)) (node (lf 11806208975238779568176) (lf 1026913083681701928) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15772442787) (lf 1008923970718318636) (lf 15772442787) (lf 15772442787)) (node (lf 3375385) (lf 122056126218266) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597603) (lf 3211615) (lf 1597603) (lf 1597603)) (node (lf 4094009381) (lf 1026919680415924276) (lf 4094009381) (lf 4094009381)) (node (lf 15906480325) (lf 1080956279746527256) (lf 15906480325) (lf 15906480325)) (node (lf 140203773452463) (lf 1144050658216755320) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7600842271574514024582) (lf 107215269789760) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 134702322458773) (lf 136352865214584) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430036119) (lf 1144024266984898588) (lf 14430036119) (lf 14430036119)) (node (lf 17114816747) (lf 120955809267726) (lf 17114816747) (lf 17114816747))) (node (node (lf 10268893333) (lf 954848892238331932) (lf 10268893333) (lf 10268893333)) (node (lf 35738221977629) (lf 1144040762276560998) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298167940976811344076) (lf 1117002670025932840) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70927023808609) (lf 130855172161606) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 29140078370853) (lf 1116985075893731368) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151792) (lf 16107307052) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1099008066820260036) (lf 1144050653250650156) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3457321) (lf 120958896275516) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1543577607) (lf 3309935) (lf 1543577607) (lf 1543577607)) (node (lf 131403519221927) (lf 954865384912748602) (lf 131403519221927) (lf 131403519221927)) (node (lf 13893165199) (lf 1080956280014962716) (lf 13893165199) (lf 13893165199)) (node (lf 1007699) (lf 9372081019704308629600) (lf 1007699) (lf 1007699))) (node (node (lf 945840594210685075) (lf 138548129915004) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 104465954029718) (lf 1117009265149542484) (lf 104465954029718) (lf 104465954029718)) (node (lf 16711950549) (lf 1080989265364287516) (lf 16711950549) (lf 16711950549)) (node (lf 114852675792889672121417788) (lf 1261594) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 102815008776339) (lf 756691608145297438) (lf 102815008776339) (lf 102815008776339)) (node (lf 139101174472885) (lf 711654512695427100) (lf 139101174472885) (lf 139101174472885)) (node (lf 105785658228184424664121374) (lf 9298275998224501112872) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358772929) (lf 103363622961166) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1026919682362613922) (lf 117660831105068) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 125908377215173) (lf 1135006071808557108) (lf 125908377215173) (lf 125908377215173)) (node (lf 130857387475110) (lf 8412580091001303466042) (lf 130857387475110) (lf 130857387475110)) (node (lf 3408183) (lf 129757271130206) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1188972292462395396) (lf 3375485) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 35737416605737) (lf 109964250579008) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 1144000075715149852) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 107761266884616) (lf 8389566517) (lf 8389566517))) (node (node (lf 117110136316053) (lf 954870333587488792) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526441) (lf 1135024766928781398) (lf 12953526441) (lf 12953526441)) (node (lf 6241869907) (lf 1008893184392396830) (lf 6241869907) (lf 6241869907)) (node (lf 139104664527037) (lf 1949806) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121508719730837) (lf 1035935127282958366) (lf 121508719730837) (lf 121508719730837)) (node (lf 8523341883) (lf 1144000076923781148) (lf 8523341883) (lf 8523341883)) (node (lf 6510338141) (lf 1135012667535654956) (lf 6510338141) (lf 6510338141)) (node (lf 9482761497348356702400) (lf 107762072190996) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 15503581351) (lf 878307492130979886) (lf 15503581351) (lf 15503581351)) (node (lf 127008023044231) (lf 123158725263456) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846282987) (lf 9298167925027583557696) (lf 16846282987) (lf 16846282987)) (node (lf 3195205) (lf 8781650099156684619868) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (node (lf 828755251310133384) (lf 837768496066019380) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1679499) (lf 131956697333860) (lf 1679499) (lf 1679499)) (node (lf 1957999) (lf 1035953272043389028) (lf 1957999) (lf 1957999))) (node (node (lf 1171595) (lf 92368641548328) (lf 1171595) (lf 1171595)) (node (lf 1482805) (lf 116561655914580) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 900825489059872796) (lf 121510330671253) (lf 121510330671253)) (node (lf 140754200461496) (lf 8117306057544056471560) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 14429642887) (lf 85771235459100) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 1117018061242564708) (lf 1548349) (lf 1548349)) (node (lf 53332555767837) (lf 1080962877890134056) (lf 53332555767837) (lf 53332555767837)) (node (lf 140204578824415) (lf 120958896275516) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 999886538786652302) (lf 109964250382376) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11806492703664705568816) (lf 1134999474738790440) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7852630117) (lf 1026943867054456876) (lf 7852630117) (lf 7852630117)) (node (lf 3522841) (lf 8191345245313766752282) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 59927477755949) (lf 131953476067380) (lf 59927477755949) (lf 59927477755949)) (node (lf 647239) (lf 900806797361922076) (lf 647239) (lf 647239)) (node (lf 9372022478413690945710) (lf 9298185950421209350228) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 96766755192968) (lf 116557897359444) (lf 96766755192968) (lf 96766755192968)) (node (lf 1098979476296204436) (lf 139651399532611) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 999917328870719638) (lf 9150539909450900865052) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846119099) (lf 140747018862606) (lf 16846119099) (lf 16846119099))) (node (node (lf 12416393365) (lf 1008913529384468508) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311901) (lf 138554572824700) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298154428528259072156) (lf 1080980470076440616) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70926889590849) (lf 130856648556636) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 55528894341157) (lf 1144006673658003496) (lf 55528894341157) (lf 55528894341157)) (node (lf 565315) (lf 837765197866680366) (lf 565315) (lf 565315)) (node (lf 9003074083391570215076) (lf 1117002670428586030) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326251) (lf 140750105870396) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9597689991) (lf 3506547) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 1008913531397734458) (lf 131403384938639) (lf 131403384938639)) (node (lf 22549364814) (lf 783712100156801052) (lf 22549364814) (lf 22549364814)) (node (lf 2007251) (lf 9371981942711529554020) (lf 2007251) (lf 2007251))) (node (node (lf 46732801155093) (lf 878287699444989976) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639449) (lf 1144030862913814612) (lf 3825639449) (lf 3825639449)) (node (lf 16711852185) (lf 9150620974244193681436) (lf 16711852185) (lf 16711852185)) (node (lf 141304224768221) (lf 120956614574106) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 8043618172539944263818) (lf 864777999202385950) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1135012671898730676) (lf 810733704497758236) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 123710025097375) (lf 864790088797028396) (lf 123710025097375) (lf 123710025097375)) (node (lf 141304224686305) (lf 129751902421006) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1026919682362613892) (lf 126453166161964) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8412634141899923931268) (lf 1008908580776837178) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121016361) (lf 1144024268998164538) (lf 8121016361) (lf 8121016361)) (node (lf 3359035) (lf 7305757420083579682852) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92919001325703) (lf 3506557) (lf 92919001325703) (lf 92919001325703)) (node (lf 106114751783081) (lf 963877535526600768) (lf 106114751783081) (lf 106114751783081)) (node (lf 51132995510293) (lf 9150368772665060474908) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980582645) (lf 130851011411976) (lf 16980582645) (lf 16980582645))) (node (node (lf 7822230220957885309074) (lf 1008913529116033048) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711622825) (lf 1026943873429831776) (lf 16711622825) (lf 16711622825)) (node (lf 6107586587) (lf 1144024267119116318) (lf 6107586587) (lf 6107586587)) (node (lf 9445872513900345131196) (lf 107763145932836) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 990895282651873428) (lf 1116999920575774750) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575611) (lf 963857191340261406) (lf 12953575611) (lf 12953575611)) (node (lf 1585337444088922204) (lf 126457259802668) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3514795) (lf 6493992585651732906004) (lf 3514795) (lf 3514795))) (node (node (lf 2751782921) (lf 954870335063883822) (lf 2751782921) (lf 2751782921)) (node (lf 8486466154191170060422) (lf 136352864796792) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1639370194860933164) (lf 1144046259633373248) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 7181131821) (lf 109963243511860) (lf 7181131821) (lf 7181131821)) (node (lf 1695883) (lf 1117019161089736806) (lf 1695883) (lf 1695883)) (node (lf 13503584176538449985582) (lf 1144039663100477540) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1216014783430647814) (lf 95667176431662) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 11363716799950966136868) (lf 123158725681248) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1761367) (lf 9371810766343270563868) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 81373390077966) (lf 8389615707) (lf 8389615707))) (node (node (lf 31337759285257) (lf 810733704162213916) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311931) (lf 1144039659006836836) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839366271999406669852) (lf 1080969474959999016) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153061709118554302) (lf 120959433146436) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 8191210140077751713934) (lf 963877533915988008) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197744817) (lf 102264245534764) (lf 141300197744817) (lf 141300197744817)) (node (lf 59930162274341) (lf 1035953265466703916) (lf 59930162274341) (lf 59930162274341)) (node (lf 3359007) (lf 120957285662756) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3178861) (lf 10000343173) (lf 10000343173)) (node (lf 3288719375) (lf 1135006071473012788) (lf 3288719375) (lf 3288719375)) (node (lf 6375989319) (lf 756690502258327580) (lf 6375989319) (lf 6375989319)) (node (lf 141303419347121) (lf 1117024663345496150) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1204243) (lf 123158389719136) (lf 1204243) (lf 1204243)) (node (lf 516119) (lf 1008922874092453972) (lf 516119) (lf 516119)) (node (lf 14430150809) (lf 9371909845535072895004) (lf 14430150809) (lf 14430150809)) (node (lf 68727732019293) (lf 96766955749396) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 32437673631771) (lf 131951865454620) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570745373) (lf 1135043458626453624) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825498701915) (lf 9298167911833444024360) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304359002361) (lf 140752387571806) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 99517145063587) (lf 107214463729708) (lf 99517145063587) (lf 99517145063587)) (node (lf 1728707) (lf 1116988374764159022) (lf 1728707) (lf 1728707)) (node (lf 6913024039) (lf 1080966177230372916) (lf 6913024039) (lf 6913024039)) (node (lf 3244337) (lf 129755526299716) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10134610055) (lf 3408249) (lf 10134610055) (lf 10134610055)) (node (lf 1071953480082833550) (lf 131953878720570) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 2752608) (lf 109961632120860) (lf 2752608) (lf 2752608)) (node (lf 137455329886418) (lf 1135043461646352504) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 86321931657363) (lf 83572212203544) (lf 86321931657363) (lf 86321931657363)) (node (lf 8120705081) (lf 1026938372113596502) (lf 8120705081) (lf 8120705081)) (node (lf 16711753881) (lf 1144046257217454108) (lf 16711753881) (lf 16711753881)) (node (lf 139105067049149) (lf 1343524) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 33537051025429) (lf 954870333990141982) (lf 33537051025429) (lf 33537051025429)) (node (lf 1135012671898681500) (lf 954848892573876252) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 140202699579551) (lf 954865381221548076) (lf 140202699579551) (lf 140202699579551)) (node (lf 141303956250817) (lf 8707745986390446866446) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 6912598055) (lf 136348770959404) (lf 6912598055) (lf 6912598055)) (node (lf 12027736550504854511682) (lf 1135009370343440442) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925227) (lf 9298185936127558189114) (lf 1925227) (lf 1925227)) (node (lf 3522875) (lf 8117450188125295378468) (lf 3522875) (lf 3522875)))) (node (node (node (lf 110511187370117) (lf 3408255) (lf 110511187370117) (lf 110511187370117)) (node (lf 132504104607919) (lf 1026927930309902400) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832804051) (lf 7084360458003596869660) (lf 14832804051) (lf 14832804051)) (node (lf 16980549861) (lf 6051171642093026263048) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237015) (lf 1035935126880305176) (lf 1237015) (lf 1237015)) (node (lf 4094124059) (lf 131956428505155) (lf 4094124059) (lf 4094124059)) (node (lf 16846135515) (lf 810740295393443880) (lf 16846135515) (lf 16846135515)) (node (lf 9445872510601273245884) (lf 129753378816036) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 52228882915343) (lf 1144021518340046878) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325103) (lf 1144001176435408926) (lf 12819325103) (lf 12819325103)) (node (lf 140752589668572) (lf 139651399532588) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211529) (lf 8191093040436098662420) (lf 3211529) (lf 3211529))) (node (node (lf 3288670217) (lf 1026916381881040942) (lf 3288670217) (lf 3288670217)) (node (lf 13490512009) (lf 131955623592020) (lf 13490512009) (lf 13490512009)) (node (lf 139104396091627) (lf 1008922878186094676) (lf 139104396091627) (lf 139104396091627)) (lf 3195211))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 286725) (lf 286725)) (node (lf 101716705222821) (lf 131954482987054) (lf 101716705222821) (lf 101716705222821)) (node (lf 876623) (lf 1117010364996714582) (lf 876623) (lf 876623)) (node (lf 139104127590605) (lf 1144030867007455316) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 110512261243017) (lf 9328681004) (lf 110512261243017) (lf 110512261243017)) (node (lf 132504104607889) (lf 1116998270033264704) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832804037) (lf 900822190524940316) (lf 14832804037) (lf 14832804037)) (node (lf 16443416757) (lf 6051198663690790535176) (lf 16443416757) (lf 16443416757))) (node (node (lf 10671562903) (lf 1134990678310223896) (lf 10671562903) (lf 10671562903)) (node (lf 138001394393243) (lf 1135030264486920288) (lf 138001394393243) (lf 138001394393243)) (node (lf 14698569883) (lf 963862685005742120) (lf 14698569883) (lf 14698569883)) (node (lf 14093889002893577273406) (lf 108863462883376) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 122606218076311) (lf 810740301231980584) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325151) (lf 954855489643642920) (lf 17114325151) (lf 17114325151)) (node (lf 15369789603) (lf 1117009263874179116) (lf 15369789603) (lf 15369789603)) (node (lf 3326223) (lf 8191345242015231868948) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597579) (lf 3277149) (lf 1597579) (lf 1597579)) (node (lf 3288703013) (lf 963877534721294388) (lf 3288703013) (lf 3288703013)) (node (lf 1925259) (lf 1135043455203901560) (lf 1925259) (lf 1925259)) (node (lf 132507192058031) (lf 138554572865660) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7600770206283894702214) (lf 102264246198330) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103915996881045) (lf 16107765899) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134471) (lf 131954818383900) (lf 14430134471) (lf 14430134471)) (node (lf 16980599019) (lf 103363622961166) (lf 16980599019) (lf 16980599019))) (node (node (lf 1261038683667218440) (lf 878307490923020316) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 68723570860077) (lf 1135033559263707238) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890928797) (lf 1026930677478359080) (lf 123709890928797) (lf 123709890928797)) (node (lf 70927023841401) (lf 120959567364166) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 15235080355) (lf 1035920282600914984) (lf 15235080355) (lf 15235080355)) (node (lf 869299194305118384) (lf 123154966773804) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 134706081079461) (lf 138554572242988) (lf 134706081079461) (lf 134706081079461)) (node (lf 3195173) (lf 122057602613296) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3342701) (lf 13221798021) (lf 13221798021)) (node (lf 7449468943) (lf 878307492936286266) (lf 7449468943) (lf 7449468943)) (node (lf 7449731087) (lf 8264898035527627112476) (lf 7449731087) (lf 7449731087)) (node (lf 140753663525040) (lf 1144046261780856928) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10403111059) (lf 16107724944) (lf 10403111059) (lf 10403111059)) (node (lf 1564839) (lf 1035944475614822484) (lf 1564839) (lf 1564839)) (node (lf 14430052505) (lf 9298167905236374257692) (lf 14430052505) (lf 14430052505)) (node (lf 114852675792889672658419804) (lf 122055723565076) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 102815008792731) (lf 1135014318951071772) (lf 102815008792731) (lf 102815008792731)) (node (lf 139100906021045) (lf 702645114417414168) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364418591) (lf 1117024660258488360) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358969537) (lf 84671925010446) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 125905424130181) (lf 13423370284) (lf 125905424130181) (lf 125905424130181)) (node (lf 1459221259480481796) (lf 109963243552820) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 130857387704518) (lf 1080987067951611956) (lf 130857387704518) (lf 130857387704518)) (node (lf 3506485) (lf 129757136912476) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7305658333200028598407) (lf 3539321) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189365801) (lf 1144016569262653498) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698586323) (lf 131951864676380) (lf 14698586323) (lf 14698586323)) (node (lf 8121131061) (lf 1114120) (lf 8121131061) (lf 8121131061))) (node (node (lf 99516339658901) (lf 878307490654584856) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622761) (lf 1117010364661170262) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867118911640) (lf 1080956280149180446) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 141304224653501) (lf 1802332) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914386186389) (lf 1026907585788018718) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523358271) (lf 131951865495580) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918370892693662) (lf 1144016568389681196) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9482770506747171569856) (lf 90169885884436) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 11745419427) (lf 139651063988268) (lf 11745419427) (lf 11745419427)) (node (lf 127008023060679) (lf 1135012668878323776) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726115) (lf 1144024269400817728) (lf 15906726115) (lf 15906726115)) (node (lf 3522881) (lf 8707854103567829532742) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548871) (lf 3342673) (lf 548871) (lf 548871)) (node (lf 6789194545579406164104) (lf 1135014320159031342) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679555) (lf 1117015862554853472) (lf 1679555) (lf 1679555)) (node (lf 1135039063399416012) (lf 1117015866312949856) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 7379454317793297612932) (lf 107212853870620) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1080969475564880016) (lf 1144019867797536832) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14295802005) (lf 1080966175619760156) (lf 14295802005) (lf 14295802005)) (node (lf 17249018101) (lf 129751499767816) (lf 17249018101) (lf 17249018101))) (node (node (lf 14429642899) (lf 711654512359882780) (lf 14429642899) (lf 14429642899)) (node (lf 1126004373065261210) (lf 1035953271707844708) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 53332555817045) (lf 1144006672784916520) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304358887647) (lf 130853695766576) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122606218043535) (lf 864783496760524840) (lf 122606218043535) (lf 122606218043535)) (node (lf 96718788228421268288241712) (lf 1035920282936459304) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8634112179769926238370) (lf 1026938369496236076) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408153) (lf 129752707727386) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7158066364012550996100) (lf 3277151) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315234853) (lf 1026927929504596020) (lf 7315234853) (lf 7315234853)) (node (lf 15906611405) (lf 9150395792063801491480) (lf 15906611405) (lf 15906611405)) (node (lf 9372026984762366017742) (lf 1144052857240010876) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 97316511015049) (lf 13422952587) (lf 97316511015049) (lf 97316511015049)) (node (lf 846777897163456660) (lf 138551888011388) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122609976631495) (lf 8412670146501176623132) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114816731) (lf 122055320911886) (lf 17114816731) (lf 17114816731))) (node (node (lf 10268893321) (lf 954870333855924252) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311925) (lf 136355549110392) (lf 68723839311925) (lf 68723839311925)) (node (lf 8265136760400524181660) (lf 1135017068535447592) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70927023808577) (lf 140750776959046) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 55528357437477) (lf 1116999921246863400) (lf 55528357437477) (lf 55528357437477)) (node (lf 1153027620231119024) (lf 136349106503724) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1099008066820260004) (lf 1144052852273938476) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3162411) (lf 122058407919676) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 2617319431) (lf 2617319431)) (node (lf 105015240155279) (lf 963872584167505978) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040845519) (lf 9150341751067296202780) (lf 16040845519) (lf 16040845519)) (node (lf 1666398940121808978) (lf 1080990369707769956) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 1220629) (lf 138551552508028) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 1117009268907638868) (lf 1515577) (lf 1515577)) (node (lf 15101239449) (lf 9150611967044938924060) (lf 15101239449) (lf 15101239449)) (node (lf 114852565098911132447113276) (lf 90170288537626) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 120407194820755) (lf 878294296917508126) (lf 120407194820755) (lf 120407194820755)) (node (lf 139101174472861) (lf 756690508969213980) (lf 139101174472861) (lf 139101174472861)) (node (lf 105785658228184424395685918) (lf 9372080988917983051816) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224751857) (lf 107761669537806) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1026913085091496068) (lf 123154631229484) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 125908377247941) (lf 864793392700719162) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071983720075411622) (lf 9150449853951027707962) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3424567) (lf 130856782774366) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188972293469052934) (lf 3391869) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1369121227842879528) (lf 954868683447631936) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14698569875) (lf 900815593455075356) (lf 14698569875) (lf 14698569875)) (node (lf 7852564565) (lf 108860778528776) (lf 7852564565) (lf 7852564565))) (node (node (lf 117110136348821) (lf 963853892469833752) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526425) (lf 1144031962425442390) (lf 12953526425) (lf 12953526425)) (node (lf 8255152219) (lf 131951998894110) (lf 8255152219) (lf 8255152219)) (node (lf 139104664395965) (lf 2097280) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103364630364308) (lf 131951999672350) (lf 103364630364308) (lf 103364630364308)) (node (lf 4228243487) (lf 756691608480841758) (lf 4228243487) (lf 4228243487)) (node (lf 70925010329693) (lf 1144019866924613676) (lf 70925010329693) (lf 70925010329693)) (node (lf 3318163) (lf 120956211920916) (lf 3318163) (lf 3318163))) (node (node (lf 15503515783) (lf 109962840858670) (lf 15503515783) (lf 15503515783)) (node (lf 8486466157489772093634) (lf 125357748519012) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1941613) (lf 9371954901322555981888) (lf 1941613) (lf 1941613)) (node (lf 3227973) (lf 9445795936206219739228) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 828759099802173576) (lf 878304193998700596) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1695939) (lf 1117018061578109028) (lf 1695939) (lf 1695939)) (node (lf 69826438291503) (lf 131956697792612) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1269899) (lf 107213659177000) (lf 1269899) (lf 1269899)) (node (lf 33538930286629) (lf 117661167083606) (lf 33538930286629) (lf 33538930286629)) (node (lf 134705007206549) (lf 8265006121918684200988) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056315) (lf 8117360100739585015816) (lf 2056315) (lf 2056315))) (node (node (lf 7895918115861830975622) (lf 107212853051420) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026805) (lf 1117018065000661092) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057693) (lf 1080966176425066536) (lf 68725987057693) (lf 68725987057693)) (node (lf 140204578824383) (lf 122058407919676) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 999903581552459926) (lf 954855489308098600) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806492703664571351088) (lf 1144006673993547816) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7315693637) (lf 131956428505132) (lf 7315693637) (lf 7315693637)) (node (lf 3162395) (lf 96768029491236) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723173) (lf 131954483036212) (lf 59927477723173) (lf 59927477723173)) (node (lf 778319) (lf 7895918118056491204636) (lf 778319) (lf 778319)) (node (lf 141303419363565) (lf 1117024663211278420) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 11812348046) (lf 116561319952468) (lf 11812348046) (lf 11812348046)) (node (lf 1098981675319459988) (lf 139651400097918) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15101255893) (lf 9298113862040845713436) (lf 15101255893) (lf 15101255893)) (node (lf 9372081034554964132026) (lf 84672327663636) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12416393353) (lf 1026906486276390940) (lf 12416393353) (lf 12416393353)) (node (lf 33538661785629) (lf 139654083993726) (lf 33538661785629) (lf 33538661785629)) (node (lf 9298167940976408625308) (lf 9298113868637915480104) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70926889394241) (lf 140752253354076) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 88253503491431971867082756) (lf 1144021519011135528) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 581699) (lf 109962840899630) (lf 581699) (lf 581699)) (node (lf 1099008066820014244) (lf 1144024268192858158) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3440943) (lf 108864805060676) (lf 3440943) (lf 3440943)))) (node (node (node (lf 10134560903) (lf 3539315) (lf 10134560903) (lf 10134560903)) (node (lf 131404458745999) (lf 1026922978950807610) (lf 131404458745999) (lf 131404458745999)) (node (lf 22549364814) (lf 810733698323677212) (lf 22549364814) (lf 22549364814)) (node (lf 2056419) (lf 1117024664285020260) (lf 2056419) (lf 2056419))) (node (node (lf 46732801187861) (lf 878288798956634136) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639541) (lf 1144030866671910996) (lf 8120639541) (lf 8120639541)) (node (lf 16711950537) (lf 9298194926834138529820) (lf 16711950537) (lf 16711950537)) (node (lf 141304224768189) (lf 122056126218266) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 8043618171440365453450) (lf 878307491057238046) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9298023808194401697948) (lf 837755302262030364) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140202833862815) (lf 131953475354668) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224686273) (lf 130851414065166) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1368103) (lf 126456924258348) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 1026922979286351930) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8120999977) (lf 1080980471284400186) (lf 8120999977) (lf 8120999977)) (node (lf 3391803) (lf 8117414159328276348964) (lf 3391803) (lf 3391803)))) (node (node (node (lf 110511187370119) (lf 3539325) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318524493969) (lf 1008911878976176192) (lf 97318524493969) (lf 97318524493969)) (node (lf 12544308438262509879364) (lf 9297942725255005323292) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712114405) (lf 140746616209416) (lf 16712114405) (lf 16712114405))) (node (node (lf 7822230218758660702340) (lf 1026904287253135384) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711622809) (lf 1035951068926492768) (lf 16711622809) (lf 16711622809)) (node (lf 8255135771) (lf 1080990365010149406) (lf 8255135771) (lf 8255135771)) (node (lf 9445872513900345000124) (lf 108862657576996) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 120958896808084) (lf 1134993976845107230) (lf 120958896808084) (lf 120958896808084)) (node (lf 12953575599) (lf 1008893187614048286) (lf 12953575599) (lf 12953575599)) (node (lf 15101321437) (lf 16107765804) (lf 15101321437) (lf 15101321437)) (node (lf 3547567) (lf 6936714443421567451156) (lf 3547567) (lf 3547567))) (node (node (lf 26940786647049) (lf 963865987097739310) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486466157489704943750) (lf 138551888052348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441399517228) (lf 9298276011418640646208) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3162439)))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (node (lf 1342104577880981538) (lf 109964250480692) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1794243) (lf 1135033559599251558) (lf 1794243) (lf 1794243)) (node (lf 13503584176538181550126) (lf 131956832010342) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 96217938927759) (lf 107214061830190) (lf 96217938927759) (lf 96217938927759)) (node (lf 11363716799950966136852) (lf 125357748478052) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1540282755446358038) (lf 954873082634993692) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 8389615675) (lf 84671925010446) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330428896601853558792) (lf 878300893853155356) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064504365) (lf 1144039662764933220) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839492374438441861148) (lf 9150449844055423057960) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153061709118423230) (lf 122058944790596) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 303139) (lf 1008898684836642856) (lf 303139) (lf 303139)) (node (lf 106115557171377) (lf 105562780467244) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307497681093) (lf 1117018059967332396) (lf 130307497681093) (lf 130307497681093)) (node (lf 3440927) (lf 129753378816036) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074084997) (lf 3195245) (lf 11074084997) (lf 11074084997)) (node (lf 7449485359) (lf 1135014320561684532) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 6420223628153316507676) (lf 7449731143) (lf 7449731143)) (node (lf 140753663541484) (lf 9298185957018279116896) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1812111379) (lf 125353990381668) (lf 1812111379) (lf 1812111379)) (node (lf 1396149973103722518) (lf 1008922877850550356) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 15101255881) (lf 8412724189696705167388) (lf 15101255881) (lf 15101255881)) (node (lf 70926889492573) (lf 103364025614356) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10404368998033204142098) (lf 131954482839580) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115557187765) (lf 1144050654123114616) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825498701911) (lf 1080989266169593896) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304359002353) (lf 130857722298476) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 125905424130211) (lf 107214866432044) (lf 125905424130211) (lf 125905424130211)) (node (lf 1859779) (lf 1135002773273673774) (lf 1859779) (lf 1859779)) (node (lf 7449927751) (lf 9297996781644673400884) (lf 7449927751) (lf 7449927751)) (node (lf 3309873) (lf 130855037943876) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176731410574) (lf 131954483085370) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5839167571) (lf 954848888547016732) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 1144050660901109880) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190675) (lf 783709907374686232) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825541145) (lf 1026938375871692886) (lf 3825541145) (lf 3825541145)) (node (lf 1117015867253227720) (lf 9298275991627431346204) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 141304224719085) (lf 1441840) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51129237069845) (lf 963857191004717086) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564735) (lf 963856091828633628) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161194702) (lf 1026922976333217836) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141303956119745) (lf 8781541969884674048014) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 11342766243) (lf 136352529055788) (lf 11342766243) (lf 11342766243)) (node (lf 12027664488512300269574) (lf 109964048859200) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449976939) (lf 1080990366889197626) (lf 7449976939) (lf 7449976939)) (node (lf 3350935) (lf 9445723847825856102436) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261111941) (lf 3441023) (lf 110512261111941) (lf 110512261111941)) (node (lf 132503030849681) (lf 1035933476740448320) (lf 132503030849681) (lf 132503030849681)) (node (lf 14295916741) (lf 900818891990007836) (lf 14295916741) (lf 14295916741)) (node (lf 16980549845) (lf 8117206978352254140424) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080579607) (lf 131951597019160) (lf 2080579607) (lf 2080579607)) (node (lf 4228341787) (lf 131956429316192) (lf 4228341787) (lf 4228341787)) (node (lf 14832853147) (lf 837761893560320040) (lf 14832853147) (lf 14832853147)) (node (lf 2089087) (lf 130852890460196) (lf 2089087) (lf 2089087))) (node (node (lf 52231030431771) (lf 92368305225768) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819325087) (lf 92368640770088) (lf 12819325087) (lf 12819325087)) (node (lf 1859683) (lf 963886874261880876) (lf 1859683) (lf 1859683)) (node (lf 3227913) (lf 8707601874500905631764) (lf 3227913) (lf 3227913))) (node (node (lf 89462576903014139050622984) (lf 1026927929101942830) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 13490495625) (lf 1117009265485086804) (lf 13490495625) (lf 13490495625)) (node (lf 139104127639781) (lf 1026937276695609428) (lf 139104127639781) (lf 139104127639781)) (lf 3244363))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 548869) (lf 548869)) (node (lf 97318121808009) (lf 1116988374428614702) (lf 97318121808009) (lf 97318121808009)) (node (lf 876635) (lf 1144031962760986710) (lf 876635) (lf 876635)) (node (lf 9298240007368016167116) (lf 1144031966519083094) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 6198790635083801870468) (lf 83572548526104) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 864788446912512144) (lf 1116999922857476160) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 16443482325) (lf 8264979100320919928860) (lf 16443482325) (lf 16443482325)) (node (lf 9298276040562678857908) (lf 8191020976244990836744) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10268893319) (lf 1135014318682636312) (lf 10268893319) (lf 10268893319)) (node (lf 138001528610971) (lf 1144037459983581280) (lf 138001528610971) (lf 138001528610971)) (node (lf 16846119067) (lf 1026913080728453160) (lf 16846119067) (lf 16846119067)) (node (lf 14093884496544365527102) (lf 120958090969136) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 105014032031887) (lf 878300894658461736) (lf 105014032031887) (lf 105014032031887)) (node (lf 1581121) (lf 963862688898400296) (lf 1581121) (lf 1581121)) (node (lf 15772475619) (lf 1135023662652096556) (lf 15772475619) (lf 15772475619)) (node (lf 3277077) (lf 8707854076080038838292) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3293533) (lf 1335443) (lf 1335443)) (node (lf 4094042157) (lf 1008905281906409524) (lf 4094042157) (lf 4094042157)) (node (lf 8634058124478226382986) (lf 1144050654458658936) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 140203907735727) (lf 139654084493438) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7600842263877932630150) (lf 107214867136570) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702859460773) (lf 16107765955) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967038151) (lf 1117002669220626460) (lf 14967038151) (lf 14967038151)) (node (lf 16980599003) (lf 107761669537806) (lf 16980599003) (lf 16980599003))) (node (node (lf 1261038683667202056) (lf 109961632899100) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 68723570860061) (lf 1135033563021803622) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218653) (lf 1035937876733116456) (lf 139103322218653) (lf 139103322218653)) (node (lf 70927023841377) (lf 122059079008326) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 124255955353763) (lf 131952670761000) (lf 124255955353763) (lf 124255955353763)) (node (lf 9445602264933595545776) (lf 125353990062124) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130307497435301) (lf 139654083887148) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309861) (lf 140749300564016) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3162479) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122137102) (lf 109963646165050) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14966972615) (lf 8412471988117571960860) (lf 14966972615) (lf 14966972615)) (node (lf 1007733) (lf 9298276029010826690656) (lf 1007733) (lf 1007733))) (node (node (lf 14161207443) (lf 136349106659448) (lf 14161207443) (lf 14161207443)) (node (lf 1564823) (lf 131955623551060) (lf 1564823) (lf 1564823)) (node (lf 16711868569) (lf 9371954881531346681884) (lf 16711868569) (lf 16711868569)) (node (lf 114852675792889672658419772) (lf 130851816718356) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 120407194837147) (lf 1144000076588236828) (lf 120407194837147) (lf 120407194837147)) (node (lf 139100906021021) (lf 109961364504600) (lf 139100906021021) (lf 139100906021021)) (node (lf 105785658228184424664186958) (lf 1135039058768003112) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358904033) (lf 90169483231246) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 125906229436549) (lf 116557561364524) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940565910645915652) (lf 1008905282241953844) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 130857387704486) (lf 900825491073138746) (lf 130857387704486) (lf 130857387704486)) (node (lf 3522869) (lf 130856648556636) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 35737416622125) (lf 1144021520219095098) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 1116978477548273692) (lf 14295916691) (lf 14295916691)) (node (lf 8389566565) (lf 90169080578056) (lf 8389566565) (lf 8389566565))) (node (node (lf 117108525703317) (lf 109961364463640) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622745) (lf 1117010368419266646) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 954849988058644510) (lf 1794139) (lf 1794139)) (node (lf 141304224522429) (lf 1818718) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506572230805) (lf 1026927928028200990) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228341807) (lf 1116978479159509020) (lf 4228341807) (lf 4228341807)) (node (lf 9371950412022486253726) (lf 131954280759340) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9482770506746634698944) (lf 96766955749396) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 15503515811) (lf 810743599766863918) (lf 15503515811) (lf 15503515811)) (node (lf 118210990497927) (lf 1144019868133081152) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846266603) (lf 1080987068756918336) (lf 16846266603) (lf 16846266603)) (node (lf 3547567) (lf 8781641079862801956934) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 1106053) (lf 1106053)) (node (lf 828759099802173604) (lf 1144009972192886830) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1794253) (lf 1135030261064368224) (lf 1794253) (lf 1794253)) (node (lf 1135037413930598604) (lf 1135030264822464608) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7379454317793767399558) (lf 86871083409438) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8855301943827497287824) (lf 1144021520621748288) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16443416725) (lf 9150422815860589019164) (lf 16443416725) (lf 16443416725)) (node (lf 16712114361) (lf 130851011411976) (lf 16712114361) (lf 16712114361))) (node (node (lf 10671546503) (lf 756690508633669660) (lf 10671546503) (lf 10671546503)) (node (lf 137451571470490) (lf 131956697292900) (lf 137451571470490) (lf 137451571470490)) (node (lf 68725718605909) (lf 900815594260381736) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304358887615) (lf 107764756545596) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 122608365592719) (lf 878307491728326696) (lf 122608365592719) (lf 122608365592719)) (node (lf 11806492703664705601592) (lf 131952670801960) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876069) (lf 1117010363385823276) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 6936714446720102334490) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 7315365933) (lf 1035926879670681652) (lf 7315365933) (lf 7315365933)) (node (lf 129757137707204) (lf 131954818351128) (lf 129757137707204) (lf 129757137707204)) (node (lf 8855513644349823500462) (lf 8412724220483030745172) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 96766755192968) (lf 13422952515) (lf 96766755192968) (lf 96766755192968)) (node (lf 1098981675520925860) (lf 138551888470140) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 118211661586583) (lf 8486457122796149047324) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114816699) (lf 129751902421006) (lf 17114816699) (lf 17114816699))) (node (node (lf 101715094446217) (lf 963877533110681628) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738221912093) (lf 136355549569144) (lf 35738221912093) (lf 35738221912093)) (node (lf 9298167940976811344028) (lf 1144024267790204968) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023611969) (lf 122060555403356) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 29139809902597) (lf 1134999474403246120) (lf 29139809902597) (lf 29139809902597)) (node (lf 1153027620096901296) (lf 138548129792044) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1062975421309026468) (lf 1080966176827719726) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3195179) (lf 129754989428796) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4764803079) (lf 3359091) (lf 4764803079) (lf 4764803079)) (node (lf 131404458762415) (lf 963877535123947578) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966972559) (lf 9297915703657241051164) (lf 14966972559) (lf 14966972559)) (node (lf 2056437) (lf 9150621013826612281444) (lf 2056437) (lf 2056437))) (node (node (lf 29139004497941) (lf 139647641542782) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543157) (lf 1135023663659057236) (lf 4362543157) (lf 4362543157)) (node (lf 16711852233) (lf 9298185919634883772444) (lf 16711852233) (lf 16711852233)) (node (lf 114852675792886373586534460) (lf 103364428267546) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6862900449933387776138) (lf 107212987269150) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100905971869) (lf 85771571003420) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202833862871) (lf 131953072652332) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224751841) (lf 120955809267726) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 8412526037914533249156) (lf 125353654517804) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172896167502018) (lf 109963646206010) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8121016421) (lf 9298023806540972556346) (lf 8121016421) (lf 8121016421)) (node (lf 3506487) (lf 140752387571806) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1188972293469052932) (lf 3416479) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1369129474381430824) (lf 954870336271843392) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8043744303020015894674) (lf 8412499009715336232988) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852564533) (lf 120955406614536) (lf 7852564533) (lf 7852564533))) (node (node (lf 6641530511650192507012) (lf 963877532842246168) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16711688377) (lf 1144031966183538774) (lf 16711688377) (lf 16711688377)) (node (lf 6241869851) (lf 1116979577059901470) (lf 6241869851) (lf 6241869851)) (node (lf 139104127525053) (lf 96768029491236) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 120956816408724) (lf 131954482855966) (lf 120956816408724) (lf 120956816408724)) (node (lf 8523341871) (lf 86871082631198) (lf 8523341871) (lf 8523341871)) (node (lf 8657838175) (lf 117661166649388) (lf 8657838175) (lf 8657838175)) (node (lf 3416479) (lf 122055723565076) (lf 3416479) (lf 3416479))) (node (node (lf 8486285992611741450374) (lf 109964250431534) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 126457260146790) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68726792429613) (lf 1117024661869101120) (lf 68726792429613) (lf 68726792429613)) (lf 3260741)))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 828759099802157192) (lf 864790093830291508) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1794255) (lf 1144039659342381156) (lf 1794255) (lf 1794255)) (node (lf 13503584176538450182222) (lf 1117018065336205412) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1171471) (lf 9664815148) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 117661167542358) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704470204565) (lf 9150449837458353291292) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523849851) (lf 8117459179931387346952) (lf 8523849851) (lf 8523849851))) (node (node (lf 1253401) (lf 783712106397941788) (lf 1253401) (lf 1253401)) (node (lf 35738222026797) (lf 1135032459752079460) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725718556701) (lf 9297996775047603634216) (lf 68725718556701) (lf 68725718556701)) (node (lf 140203773386943) (lf 130854501072956) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 999903581552459918) (lf 954870334661230632) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115691421873) (lf 95667175669804) (lf 106115691421873) (lf 106115691421873)) (node (lf 7315693605) (lf 1135030259721961516) (lf 7315693605) (lf 7315693605)) (node (lf 3195163) (lf 103365099356196) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630683653) (lf 3228009) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 1116991672963498036) (lf 1433647) (lf 1433647)) (node (lf 909391) (lf 8264852999531353325596) (lf 909391) (lf 909391)) (node (lf 132507192107185) (lf 1135039061720793172) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 96766755192968) (lf 117660831580246) (lf 96766755192968) (lf 96766755192968)) (node (lf 516153) (lf 963886877818667092) (lf 516153) (lf 516153)) (node (lf 14430150857) (lf 8265105201110486532124) (lf 14430150857) (lf 14430150857)) (node (lf 2072701) (lf 1212436) (lf 2072701) (lf 2072701))) (node (node (lf 828746454143238280) (lf 1026927927893983260) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723570810925) (lf 139654084452478) (lf 68723570810925) (lf 68723570810925)) (node (lf 1826911) (lf 1080981569588084776) (lf 1826911) (lf 1826911)) (node (lf 70926620958785) (lf 129757271130206) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 88255274378863047984037892) (lf 107214061027372) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 1008901983707070510) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 1080987067548958766) (lf 1892455) (lf 1892455)) (node (lf 3178801) (lf 120959433146436) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 855780697969049742) (lf 1026927929907249210) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 2752590) (lf 837755296490553372) (lf 2752590) (lf 2752590)) (node (lf 2056403) (lf 1117024664419237990) (lf 2056403) (lf 2056403))) (node (node (lf 83418980840614172431630340) (lf 756688309610414104) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362543145) (lf 1008923973604081750) (lf 4362543145) (lf 4362543145)) (node (lf 15101141145) (lf 1117024659453181980) (lf 15101141145) (lf 15101141145)) (node (lf 139105067180253) (lf 130852219371546) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8043618172539877081226) (lf 109961767116830) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1135012671898730652) (lf 864776900026302492) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 140202699612375) (lf 1135006070465789996) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224555201) (lf 7231862345302922264590) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 3154452519) (lf 16107266092) (lf 3154452519) (lf 3154452519)) (node (lf 8412670172895966150788) (lf 1035930178541109306) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 197918938923048) (lf 1080987068354265146) (lf 197918938923048) (lf 197918938923048)) (node (lf 3440955) (lf 8781496945983028166692) (lf 3440955) (lf 3440955)))) (node (node (node (lf 84122371432581) (lf 3359103) (lf 84122371432581) (lf 84122371432581)) (node (lf 132503030849705) (lf 1008913531800387648) (lf 132503030849705) (lf 132503030849705)) (node (lf 12544308438262509879316) (lf 9371729701549977747484) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712114389) (lf 5460875831733246869512) (lf 16712114389) (lf 16712114389))) (node (node (lf 7822230220957683957892) (lf 1026927927625547800) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9150449853405299277976) (lf 1035951072684589152) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14967087323) (lf 1117024659587399710) (lf 14967087323) (lf 14967087323)) (node (lf 9445872513899808129212) (lf 120957285662756) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1302559) (lf 1135014319085289502) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 1116979578671136798) (lf 12953575583) (lf 12953575583)) (node (lf 17248821471) (lf 136352864600108) (lf 17248821471) (lf 17248821471)) (node (lf 3383707) (lf 7231862348601457147924) (lf 3383707) (lf 3383707))) (node (node (lf 3288670245) (lf 1008901983371526190) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 139651399680126) (lf 13490512069) (lf 13490512069)) (node (lf 1639378441399468076) (lf 9372062987713613070400) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3227975)))) (node (node (node (node (lf 1597575) (lf 3539287) (lf 1597575) (lf 1597575)) (node (lf 1342130966160048162) (lf 954862086377865268) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1925315) (lf 136355549151352) (lf 1925315) (lf 1925315)) (node (lf 132507192090855) (lf 1117019164847833190) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 113810124972175) (lf 98965711314996) (lf 113810124972175) (lf 113810124972175)) (node (lf 11363716797751741415444) (lf 125357748936804) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1540278906820018198) (lf 1008916278163537948) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 8523833435) (lf 1163278) (lf 8523833435) (lf 8523833435))) (node (node (lf 1261021641035644936) (lf 837755301926486044) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 33539064504349) (lf 131956831969382) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492372788973043740) (lf 9371810772940340330536) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153061708313116862) (lf 129755526299716) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 319523) (lf 1008913530189774888) (lf 319523) (lf 319523)) (node (lf 141300197728441) (lf 13422952492) (lf 141300197728441) (lf 141300197728441)) (node (lf 130307497681061) (lf 1135032458745249836) (lf 130307497681061) (lf 130307497681061)) (node (lf 3490079) (lf 103365904662576) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (node (lf 61026184060943) (lf 1144013270727770164) (lf 61026184060943) (lf 61026184060943)) (node (lf 5302181903) (lf 6862945485923151052828) (lf 5302181903) (lf 5302181903)) (node (lf 132507124990128) (lf 1080990369439334496) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10134659219) (lf 125357412974692) (lf 10134659219) (lf 10134659219)) (node (lf 1564857) (lf 1026937272601968724) (lf 1564857) (lf 1564857)) (node (lf 16711950551) (lf 8486511165991677591580) (lf 16711950551) (lf 16711950551)) (node (lf 70926889361469) (lf 107762072190996) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10404369013426366930962) (lf 1116978478823964700) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 106115557187741) (lf 1144050657881211000) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332690001951) (lf 1080990365681238056) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304359002305) (lf 140753327095916) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 125906229436579) (lf 105562444922924) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 1144009972528431150) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 9298023803242437673012) (lf 6912794663) (lf 6912794663)) (node (lf 3375413) (lf 120959567364166) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959783715618958) (lf 1116994971498381370) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107603027) (lf 1008892084880769052) (lf 6107603027) (lf 6107603027)) (node (lf 8389599349) (lf 1144052859924365436) (lf 8389599349) (lf 8389599349))) (node (node (lf 99516339626131) (lf 810731505138958360) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639529) (lf 1035945571368353878) (lf 8120639529) (lf 8120639529)) (node (lf 1008923978503880856) (lf 9372062967922403770396) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 141304224719069) (lf 1540156) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51131384569883) (lf 963877533244899358) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362592315) (lf 1008892088102420508) (lf 4362592315) (lf 4362592315)) (node (lf 8265145767599913156766) (lf 131953878057004) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141303419248833) (lf 8781650056275731136526) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 11745435815) (lf 138547794247724) (lf 11745435815) (lf 11745435815)) (node (lf 12027736546106338197510) (lf 1008911879311720512) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 893035) (lf 9298194943326812946490) (lf 893035) (lf 893035)) (node (lf 3375425) (lf 8191345257408394657840) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92919001391241) (lf 3506559) (lf 92919001391241) (lf 92919001391241)) (node (lf 106114751733905) (lf 1035935129564659776) (lf 106114751733905) (lf 106114751733905)) (node (lf 14295916693) (lf 8264952078723155656732) (lf 14295916693) (lf 14295916693)) (node (lf 16980549813) (lf 8781289765007005958152) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838675991) (lf 131954482806808) (lf 5838675991) (lf 5838675991)) (node (lf 11585104751533025091610) (lf 1117015862219309152) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14967070931) (lf 864783491727196200) (lf 14967070931) (lf 14967070931)) (node (lf 70927023726687) (lf 140748495257636) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10551960982613777399830) (lf 107213658357800) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325179) (lf 783718703803252776) (lf 17114325179) (lf 17114325179)) (node (lf 6913040483) (lf 1008922871206674476) (lf 6913040483) (lf 6913040483)) (node (lf 3326217) (lf 7305757411287486660628) (lf 3326217) (lf 3326217))) (node (node (lf 97318121824421) (lf 1035923581135798318) (lf 97318121824421) (lf 97318121824421)) (node (lf 110514207752328) (lf 1135023663994601556) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104396091621) (lf 131955624050772) (lf 139104396091621) (lf 139104396091621)) (lf 3293515))))))
set_option maxRecDepth 524288 in
private def p34640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42c42c183f7213939de24d80250042108c2378011052603d416182bf0046073c85990b5212a39dc85b85c10c42196c351907f166142de16082bf0e3619542e34e778846106c04a80930aba066c85b872f157639dc4b050b795a625e473bc0d31ced42d6012841300220f5c1ff50b38042004414980f514da238c53c80d303623a12858c5830b9142be31085caa15b006400882f5011a291a852c7e1214721bc3e0509f85860afc55bc09501260642538c6af0e3929360ec81d7158627c484c8ac6948f42244564a2385a207e40f99015053d27d63bb87c9057923b647684bf214923b684f8693148e0aec17482f505de0b3415f89ab2146133c2618ab7144629c44768ad70ce2034c52687350e5e0c545748ae115da0a7435187c10e361dbc31387e113e9428e84f8693148e428c54c869305ea137c17782c3057e42b434982ef14d21a4c15f872f215e0bd447350af81fa2ac4351871d0ab6255a856c095012641b407e90ad151225d4397819b0ab62d02856c73514d142ae567873514d9429e51d8735142d427e33c909f004619e40088675039e19dc33989ab0846104c01090a7098612fc263852b01ea2a6454890ab03622a72855c8e701a63de42888aaca15324243938904a107008c00c871b0e3a189c31084a92105429e33a86730c9e26ac56d8ae9214a2b5c39a872714e22b8457683790ba21c6c3108adea14b135454a4a47948e133c851c4b9152927d685289f4948f428c5238ab709862a42852c2690715428e174909f9446130c50d509b853a41be3e0876f0f1a0482523c2ef05820afc4d580932136291c5388a4d20de075c4fa82610c4a2b82523c2ef0986291c534509d839216c2523c4c3097e26ac84d8a47213a034c33882cd0582427c32a85c715321cd485086a30c422cc2850c7350e5e1e443548b40a137291c84d509f857e025418884bf1356291c84e80d30ce20b341608093213e1e44528906f15f2075c4fb862504c11e463978a6502420c543c8829d0ee61f1284fc2bf012a0c444d5871b0c4218ac52d8a0303ae41ba84ec2f505de0afc47188f911da12fc84ac8f120da1cbc47e89090d46188438d4a4783b242548378a47149b0afc04a8a4d06221abc3548aed0e522ba284dcadf09862a82523c2bf012a130c25f8a99148e1cbc18886af156142561778a71098629a2837c67105ea0b341af8315057a1f243bb87bf053a0a6c06981ab11b526ae04a89ab134e42544ce909b131a41bc397867313661a4c35182bf059a0bd4174871d0e360c4446b89850a6e189c3108989130226941af81db213a266425c855b132a252c06980fd0242404e15e90130f15427607f82bd0f9e1dcc40e9003132a133c4c8509ba12a26744d380950046006417786930c9e197433a86730cee26844d789950e4e26cc1bc871d0e360c4429b86270c4226244d281ef0d3a15fc16580fb0952266422e901d2005425600c8011212942660f586250b95425e3c7885f0fc5425626c84d51126023484450938ce61a4a848c3790d46423e823871c941f283c4f1821914c942361a68170a1171a8c32d5089812602c2823c42308360254049802500460064008855f208e0642743c0b1118d3a0634182b29cef02540498e771d0e05ec7405087819e3dd2842c1910abd420e0f782caa1030254010801101ea03c40b88349051141fe39a8af8a0fb1dcc3c8507b8ab6066a83ccaff0846106c542904b0e6a2ce435187190e360e142af50778d5e196a83ad075035a06ac5155075939e06c44dc507394f206b44df5071804600440e6506f935e263439a899ca0db23c4482873511c541ae098808ca0d308b478550678e6a2ce2832c0930169418e43c881684bb1a8c38d425b84b60b1412e5061834207ba3c3c8490f0d1bee27e81508def1bec32786f69a3f1aa41874d1185b60b546884d1d8cfa1be22dac36107260af480987de8b5f079c2c485c6875f16bc32885b487570ebc15f83aa9a33347c68c872b1a39417e15f82c5042541766f78e5b0e52397282dc6810b5541663a5905786f21c7282ac2f10429414e1d1839b0595414625383eea09f40e42ca88398fe2175c3b6c76d1071413641f87ed90ae1fb23dac2eb042a0b141d34247848e0af43da885f0f990fc61dc83f0a0972cf457f872f150941260859000842f078c2e5421184220b0410b5047820a040c2af84230059411604980a6a08707ac820c5830b8d40fe4c885d31541274e4e985d312f940f604980a5014e022c044811107020bc4800503b90ce1eb281cc3b30b2a00d41e250378b2a17ca81ac2e3075140ce4248824a06300cc0fc806a8f631db43d8502f8bc6109a0dcc03907660f140dc902d8fe21e9e41787a6a05713fc32d47af90d21eba814c23f0135409e2818426a04b013c03550238bc208f410f5021807207dc2cc81b6a03f0bb41d6501d8c9a206480dc86f10a11fd643387f4a0331e94434877aa02f177c2f95015857a1efc809c8790f914046103808aa01f014404d500d8136101410f478190ce1e02805c8670f2940262cb85f2a00f0ae415d838ea00b144433486c8906720d4419500388ba1272800c1e305953ffe1bf86af06193ff622880aa9ff706f40e2802c9ff30d8c1c94ff783d617327face570ba235127f9c1e30b8d3fc6259810909c93fbe1678315071930b616782d91859) (ReplayFast.packedGroup 6 0x1bc42ff85d116251e3e1c28f7c85bb0b7417e9097127e2aa447389ab012a05b4842831306860d2426b84bd13b6297c542890115ca09ac16b835f01fe0e2c3ef87e30eee1dc43e4878f057a07cc09242dd85fa425c49f8aa911ce2b2c4d58093019a039448082dd2152142c0b590b5097a149c5728b3908ba03fc334847710223a1e3b7878d0246019c74350b58846104c04a8023002214ac33f8d1f14be42b4542904b165a1a8c37985ff13b62c4c0e68317216706b47cb50ad95fe108c20d809505c60ea41bc8377167a158c4b885411f5a3e2e17d8f8aa15326ac17e9097127e03944808aa911ce42a456550ab8cfe1bd2854c2dd012a05c4189834f06860d244ed8b3914be2a14135835f0e6a2bfc25e857b15ca14dc07f9003103e0e2c850c7750fc9425e17e8aa911ce2b2c2118413004200440ac909701e2135c57f852d0a263b9284bc15905fa2aa44738acb0846104c85090970a59429e14280b4a1430bf455488e715963b942898aff212f135c480908f81a23ada842c423082602540b7816d069e14aa83fc5830b5541ee84b8124a0eb217c3c748e785fa239c2648aa8a0df0dcc18448e785fa239c57284b7155141b67428a069efb0254049811120f53de61718685004600447be48e785fa2cb417e8aff0d0a26ac011801111ce0b8c7bc8b3d0e4e2ce47bec34b055e0ac42448f7b8dee17fc0e64f798936024c1bc88ed1ef21c6c3578a5f1d0a281c13d825a9ef3138c1bc841b004a0064310862707ea281c7bc833d13b6086452f4f7985c61a1400c8011074e0ac4142848d1eef021c1ff4e858432276a473c49b15fe1a14542904b20f21cd459c88e7149b2404476c4d11551239e3138a0706c2188459081d90d46126c20d802500320fd416b811701fe138c47390130249239e0498067118e02cc1ff8637090a1bc217ec2fd0ada239c2678a1a91cf15b417e88ed093626ac211841b012a024c4738a27149a19d434982bf05860bbc50b90a70e5e41fc51f4a4d8ada289c24d80250042108c2378425004628ac5268693057e0bbc50b90a70e5e28cc51f86a30cb61c6c310858c949b193c33990a714761c9c5198a3f06f21c6c31085d1145d239e2b684d514351e4633a90b105821a4a2b6c67905d21a4a17ec8ed093626ac20d8413004a008c010801900220a4c17e86930ca219d433b83d7039e15b426c84d501ea02341f78a91153a06c447380d31eee3a142e8859503f62a945508f7d1ee618dc2e2456d80460a4c00882fd0d2619d40e786770ce6197432789ab11da1e44526856d159e2afc3938ac715a60de438d86210ba22b0a2b6c9ab11da0bf4349865d0cea19cc33b8023052600440e78a4d0f22104c211852b0c9e0b4424d80211ef22c5c3938b1b06f21c7482380f511ea41d42b64f798826108c295849b1ef2136c556872715620de48474f7983620b441498021002203d42b690a906f21c6c47e85d11cef188447c456d81fe034c14f8f790f7e15b43bb9084949b104c211852b004a00441eb82d10526008455d8af1160611740d88a9909b603d447880d3053e3de47bb87bf0d721644427479185a21e445268abb15e22c0c0d8832d05361f043b7878d1532136c83680ff156f034c0904a4d8f220b4439a90ab162e06c4526906d09b62ab2526c0ff01a641bc14f47918826108c2958011052600845368a7514f22a240d8851114d2136c07a906d01a63de217ec9ab052623b424d842308360254049802100220afc16182ef0d1e0bd485684d5099e03d4526879114da29d4471867101a603fc55b8a431cee2a3483f8a6d0ce229d42118413012a14ac54485111ec60bf45114e7786d6288a55bc09506221aa43578a890e4e2a323c8c49b004a0084211846f05860afc73b80ff0f222aec33880d31ef6195455b8a510d5241dc5818729160d2ade3388ab69ef702541888a51156f0d7c511484f8eee213c326479181fe0b0c16082bf05a2126c04a872f156e3dec1888791158e2b4c31090b68f2303fc33880d302421e443c5871d0eee14dc842c81720053dee07f8655210a172422e80d307b2048424f90630f152ade39780250042108c23782d1156e1954842867101a63dec83b90a0a10b42ac3518ad29ef71cd4168867101a604843c8878b0d461ddc5928a630f9207648594ab788361cbc21182d1012a0c4455b855f0e3a42d273bc423083602540499084949b23b424d8025084642b426784d505ea0bbc16182bf13560b4420d80950126006473b83f51ef62934842d06d11e21cbc484907f8d46421438e4a4d857e0b4404a80ff20fe2aec52690ab0e5e0494569878b0d461ddc18887c9149642ce1af82bca0ff03fc04a845d0ce2034c091878b0f1a1ddc3b788170f822044801829d08ee0c4c18a856d061229427bdca6d14ea238c22e867101a603fc091878b0f1a1ddc3b788171022400c2b684769cef42b426784d505ea1a3c17782c305820afc4d582d1052623b404a8023002241fc0e78e7707f6172432a83111ef629b44718a790ce2034c07f81b102460a7c84ad0a30f193dee0108011052603d4168849b0846106c04a8093212a03fc85990af0aba066c7bd872f216b2b4c33880d30f213dee211849b0836157455d8af1160e258406981b10a8a3dea859c2d1024a2b1c587878d0ce2034c0d8876f0f820a7a83fc0230022)) (q (ReplayFast.packedGroup 6 0x160c1f285c4a1834304583872516054306398872b168139de4d58e770e62298c85f8219141542fe049827b1ed539de1bc8e76a0e7008c00c86210c4e07ba73bd0bf075926ae57c8731166123c60ac8a4d1426008c0108011039203bc4d5835911e239dc1b986af0e35279e16e81af1426008c008834d069607244f3907311e3004401080ef2166430439588f11d0e289a860c909147e3a1e0678e86a16724c43958946a0e7004401080ef06f21a8c38d90731cee174c49d8621127141ce51986210ba628ba73bc1ab0ba63ae40678e7711f9279e16e81af14260d044ce872b13660de435189e6942702540118011109a284c398872b1eca42cc4d7898913661bdc35190730bfe1bd40b981cd134219fc4878985064642e60d98ef0a167284c398872b1eca21348598a6314ca0de486050b394261cc43958f650046004485c90b306f243044a1832321860e9c17181c9135606ac77850c3850a232a860c6f70d4617fc38d86210ba6175458550b3804600444a38b4106461bdc2ff81cd21662c6a85cc09502e141ce01080110d461bd433e867f01e93d962128413166a2cc437b86a30c1619ec37a49f7843227da509d0c1075506be16e84230826008400881af0a5a14ac509816b01ea19fc7b2907307560b8c1d483792172430657c90bf850a22e285cc72b166a421614288cea0e7008c008906f210a1cdc540898d151a1a8c37985ff039a41cc76d5085a0de008c008899d160e1a8c57c86f30bfe073457881ad1db53d9685c82e307520de44e6872b13c5284e16e81af0826108c295852d012a284c0b6834d2171284e16e81af0826108c295852d012a008c008816d210a0d341a386ef039241bc5098737142e29b44c688e30356034c7b24a13804600440e4868909c213944ce8abb11e22c1c5288a2714ea284c331878f0356034c1af83fd12c2399c07e8a22a17b049485dd07d10c506be16e847b0912121424381aea0df1cac3968a749ed7189c12d49e79312269c4d9871b0c4e218610c8980909b025483747ab8f56213443049b985c60ac20d7c423082602540d7816d0a62279c7b589b911b622144894f6b812a347c0b6809305620afc16182e303223df44988a5114ea258418c8f6a9efb1cdc4df49e7812a104c211816d0a62347c04980230022279c15a82b1039a0afc16182e303223df43958737151a2a0435190878bfe1bca7bec0951262294453a8961065e3dae09d8f8893cf0254209842302da14c468f8023002207244f3899d144e23c449881ab1ee2421a4f3c0230022072404a816d0e561cdc4f38f7d1ed6285c471888512453df635186d71efa28fa7b5c3ab0de63dac0d58eda9ee30cd418e891e9ed728cc51f863706f21c6a4f3c09502da235c4878985066a033c7b441af88e22b9429486db0dde06bc46b899d121e1cdc4c6834b130a22160678eb6835f279c85d86b70046004448988db110a26e40e480cf1eca3dac7b881af0362177c2fa904d078d42ee1a590b9937e1cdc4e649e7884a009401189e706960d1485c8a750e5a2be4583865b21760acc15f871b0c420ebc2c650bb804600440e685830ba62bd285cc02300221cac39b8a8d14862a0432d90b9056607342c185d314f942e615f871b0c4e08644f449e7804600440e48a130e6e3df450b834113cd284e2ea83af15e1279e3958f7d142628cc51f83790e36189c10c89e69efb06ac2ea83af126a23d40678f6495cb108c209853111da29341a482fc949b267439889ae9357289c3988a3a9203428c42d48ed91da2c0c3998a7491db1cc439b8a8891cf273439889de85fb174c2ea82fd0e622bc47be8af485fb2c5c7be8b2485bb0254011801113560bf416e8a3705a2239c2858a4d11da2b9457f8901091214a4242816d16720c4c3358735150a0cfc4ed81c914be06ac34e829b0f861dc443886cd0bda17bc1d78b129203240451b80230042004456580f501a6276c85ac1c91d0f06ac7b24ae5920228dc04a8093004200442ba85270a4a064c59c8acb01ea25c433580d302da03f4189829d1d0e1f02476c8e715ca0bf42118413216a23b429550b589ae2aa2572c9ab05fa0b7451b88e7149a0b442948acb0ce22b94189834d068e2a1452f89db06be06ac135829b0f821dbc3f0838a95cb0bf416e8a37012a347c52f8ae5063a276a572c2fd012a29344d582dd146e239c0b680cd0a522b2c338850b05a20a743e28773102a11dc22e8ae5098a2aa2526c8e705ba29340108011091203da0cbc3770321064e0c982c7032d293617e893f05ba28dc5268eb69efb160c7be4a4d81aa033c5268aca91cf0bf404a88e702de24fc84eceb7212f3b9483cc15d1d95239e17e8aa9019a41e44d582fd05ba28dc16880950042004426884b7120203bc572817101fe0c4c473834d167219ac84d48e7899212dc473507993560bf416e90b5165a28dc1688acb212e0254010801101ee05c484e8b39069a276c1a38a5f01ea131426b90792096189c85bc219140d425e04a816f212e24fa84eca37159619c404a8021002242740b78171019a03d418984d7098a0a7457f8ae50f8a144422e8773102a11da85ac2fd155142a60118011039142765658a370042004449f80f7212f035475b4f7d8046004484e4b218cf617fc2d586550de1239e57f8a85209641e439a8b2d0c422ce459086a30cfa) (ReplayFast.packedGroup 6 0x6be04a909683030b740d781810ede1e7446d88d70e5a1c945448885120a250c8478ace920b0254049816f11e215d42928a3b03262b3c069877112e9235e3ce8b410e662a3446b8ad31d6e034c0688a3f128e23c604a834902d9236e16e81810ede06bc010801111b62d043998a8d166a23c446b80f1069242141d548f9a176048a478c0210022235c07a48db85ba1dbc0d7802100221cb43928b311512236c44280f491b70084008888501e20d2486183aa910b1324556479d920a1c94484476f8f3a1dbc47e8093214e221a3b7c1af0f3a238c3b7891b11e224e446d888511f1246e03380930162222a478c1af0f3a238c010801101de1e740d780210022238c07884c91ef22a923b7c2dd05c21e740d7802100221dbc471891b019a03bc078812306960b8c25a83a906ee23c248dc79d12723adc0d7879d05ba0b843b788e303020254049891b06ee064407d812492370b84211841b1296246c069892b0a4612d44a8c5670af5252e06789510f8303f4092476f85ba1e740d7878d0ede1f044a5866308e20b84010801111c603c449c847100420044078847111f22214069890f053e06ac489494b8f3a06bc46d8ac71296238e29388e29297024c0108019002203c44958939143e033c74190a7010d24e61a582e3121b19fc15848db8f3a06bc29188e30992236c55248e3812a423246dc4c9124e132401080111ef203bc4428a1a91af1324558479d830206bc16e879d11ae237c26488db0e5a2ac246fc0950042004407880f5069e05c246dc4c914d1235e3ce890d012a05bc396909d128d1e7604a8093004200442ba85270a46064c078879d0e5a24244a38ad310c225e23cec021002203c404a80930326248c53688e310c2254a0c0c1af05ba236c0c0879d0aea149c29188df12da008400880f111fa24ec563886181a21dc23cec2dd035e236c0c0879d0aaa14dc2a7886111ad243604a816f213a248a47cca1f211e246a46bc1810d6e1bf40498019002223f44d38a8106f2230c46e8e77016a02c40468f6509920c4c1a6834b2102243451948618126006400882db12da23f457089d301fa230c09280b10f1602343bb84c9102e400c563479d8d461c741bf83830483296c4eb8a028303237c3518021002206042ba85270a461c7438c80f106fe0e0c310824111f225a43b8879d123e0344525479d8f3603444f88219138d1e6e2e989388ee302540498f431ede05ec7b0424180420044078809511ae26244a5890f132a04ec0688f608303218446f86a301261dc41ae8383131a1c6429b854f0f3a235c4c0894b05c223c40c087770f16049403380b1050e190a0c0c79b0f92060412082bc8f3b1dc44c688610f39263638b857a8f3b0e0c16280930ba61754321863d0bfe0a1c54e8b0b01620fec857477190c2237c35188dd0e361c7431086270a6e153c50982e111e226bc04a8093131a26244c0894b134a0d7c0ed82bd0f921f343bb87710f161e74092812102fe019c066813b12fb02c40b7888a90c3237c3518379217e23744ff897d10c226224ffd0590a9e42fc1bc88dd0a6e1c6c3108a1311e20b844d7c5d313fe296456f81d706ce0af43e78773103a400c56184c9207d266643c885891b706bc16e89af06f2236c46e850b0aea237c82c871f0d2a282c85f862120e6431432f89991427235c47cc5d311f126664cc894b12d3174c4b44999933226242e98a58933303f41708369142626044d281db057a1f2c3e7876f0ee6214440e8991099212f44ca899908ba19342dc849e94270b8450987770f920af40ec81d713fd284e0108019101e174c81f84c9097a2b0c08a8adf08ba11dc16580d305c628ba505ca5b11863e544ebc21913ad274e04980670162230a4d7c2dd135e2cc43998a80935f0b740498a13135e241454489d300ce02c446549d385be274c092878b0ba617543bb8b25162e1f2431090c92086282a509c2dd0e66263450985d30baa19545348a7d14f2188482186430b8a0a1c1fd9088a197232c39988a8a1930d840eb82bca18b26bc2e98b2491b7024c46d89d7214e225a46dc37911b63e54461837911b63e5485f889a9f2b024c73b90a7140539de049827915330eb4160825691b706bc46d8a99046e39dc04a8093099202d41428ac7210205bc847893a9cef024c00c8011011a02bc574c28515492a661bc88dd0432229246fc095012615540c948dd812a1abc18848db86f223f485f88dd11b6235c13288df050a221a46fc8db11ae008c00883ad05c6072446f89df83563e52486c2e10cca221448b891f121a075c1b380fd057a1f243bb87bf053a034c49584c9124d23c607f80fd12b906be0d789cd035e0b7439589e305ba1cc40d788f113bd274e07f80fd15d21e3c4ba48f1835e275c47883790d461c6c31081af13a60b72478c2dd0e6e26fc0d7c2dd11e241bc0d783cb951a1cdc58341af85ba23c447681af0d1239dc4ce8af90baa431454c8af109c20f2c59050c78fc6217642f885c9cef0b7447686a30e6e2a04531c98d1427174c2ea8a7d14f2279e31085830b8e0b1438d48f1835e0b7450989e72182431c3988e771356430485f8a0b142623c44a1833f0432298a863c2dd13ce43044d58a4d035e284c34490c70baa431454c8af109c21a041e582fca18f430473bc33d05c639da862c5d30baa2a6457a8af10c42))) (q (q (ReplayFast.packedGroup 6 0x231c39688ce91b7024c05a88c7119e1cb446d88a892af009420d842500320fbc37886550d46191431e82770c6623f60f185c891bb17fc37886450c7a1a8c13b88dd0c651dc6120877109922a923b8c241004200444c285750a4e24ec4c080950126064c4b68ac70ee203444ab88fc930b02544c2816f0482255c46f498584820084008893b035e2606078895789ae2a92484c37512ad23760f190b08edf06bc4454241830223741208953102d090646e824103020bac1a689090cf61a4c596893b0ede19ec1a5834d084a106c04980250042006400886a306f21c7412e89570c5e078c2c190b120a2129c1fb90910b5603bc37781ae92af077c13982569213090446e818100220d2c01181d105d62424107827f11852426212841b058a077c0f1862f04ba1dbc8498b2c91bb090446e834b03020a041758023002224242ff81d11247083c16283ac9213060446e82810c8923760c088dd12ae0b1415f8909124525a6253855e92af25a40c0895307961a8c38d818112a60f2c31088dd12ae25d62ff864492d3060446e8909850624224abc9570e6e29e42e78a7c92af2bc42e78af49247060446e82410046004410786450dde17fc0e8834f054a06bc4988737124523760c08953012623741e582fd140e1ddc7428968923711ec32d48dd8302254c12082eb05020d0452f89db075a0dd485b48db86ee0eb217ec3830c4e077c1304241848215b44ab818104820b9433f82af03860ac420980250022236c35188dd05fa1bd4379848907ae1394270891b040e18dc48284a707fd246e049891b12e3020c057496994be290c39b8a5091b7236c4abc18104820b9433f82af0386025468f84250826182c37986a30ede15b440b90ad14bd09060c0824112a70bcc849494b870618ba40bcaf9165a1cdc54042418482060457c8b2d0e6e1dbc54082eb06f20ea2120c0951a3e060446d88dd048209dc4a589530e6e205c5284953948627a410c89be929741b452f49478cf6421a478c2c5057e0852120c18111b6237412084230826008400888f10a5a03dc0d7893112461cdc49f48f191b6060446e824111e2024c057891b918e242645c8737115123c604a8021002205b409880f491bb0bac1bc8281074d236e0c083cb0f1f0a041d543cb8796412a120c095048214a40b8476f95f21cac59a42418cfa025468f818100460044120878f0d461bcc3e38a5f146e24fc18f8b2d0bfe2c4c3b789da8f1f06043c7904b0f8f0bcc349478f83020bac34982eb0846106c04a8aff14be28dc49f8b3d063e2cb414083a706ee25c42b1854102763e42120c1810cfa1e3c17580951a3e090435187c714a22be414083a706ea205e4fb89cc8f8f0bac3958b3505020e9c1ba8a0e848319f43c780951a3e1bcc12090b30f8e289c3958a3e8f8f025468f802300221f1c3958b3514ca17fc18f89e303a242e458d47c7812a347c011801114a20c7c3e3424183020bac1bc871b074e09cc31b82408f1f1e3c5138737142d1e3e1e586a30de6025468f802300221e3c5288a75062a1f1e57c85ff03a22bc485c89cc8f1f025468f802300221cdc7be8a811ee217fc53c876f83a242e217ec423082619fc17382b10dea0394075852c85bb266440b418185ba23c439b872b05fa1dbc0c0809311ba1f1c3c789b30ba617545588b291636160c33d85ff0b560ff405888da8f1f0bb41bc878f069a0ea23e3cb35154a1314848478f85da108c209909106f21a8c25d878f0e360eb43e3852d0c6e1bc246ec8dd079523c617e876f05ba008c008899d15f223c42e985d515ea2bc42c1867b0bfe07242d648f18ede060417e88f115f20bb421184130046004433f89391ef20d2c07282af0a5a3dea478c2dd0ede267417e83cb0d462be42e985d515ea279c57848dd95021a8c53143cba0de0f2a46dc8b90e56233a3e4c1611da51dce0118011039a0aca17ec1810ee60b743b782fd0f92236c47689ab21820de485f82ed0846106c04a8093004600640c882cb03de41cc38f871b0abe195425385c491b704ac0d748858826009400884bb098a0f423e4c9310e62250a0d7c1af1d6d0bf63b982dd0ede23b4860837903020bb44d58a4d082602540498025004600440b8816f075a0d24073812b039206443e382fd07ae0f4426290470e3a1c7c32a86370b591f1e211841b0c9e1c74841855e8ee70b743b788ed21820de40c082ed0846104c2958485090e2b941d4476f83020b7404a84d70ede1dcc0b785270f8e23c444247c7812a05b452380190022022c8328aa5050a0d4c534872d0e662d043bbc37f11b91dce04a80930f8e064c26084d7099a033407287730cc6199450f47739322246c50d841b003200941f78a910ee60c4c14e87bf0eee1f242ea8aa5207e2a544ab8a9d2162040484c81d5057a0db44f64773812a05c428588db053e1f143b9881508ee117454a48db8356270a3e3c4c109ae133404a857502e205bc18980cd01ca04ac548866312121efc3bb881711b62a523bac7750f8d246e16f82d5130924264c88a1b05be0a7246dc537012a024c801810112ae15540c88ab106ee236a3b7c76f0302135c75b8131148d2416351871891b71cb453448d78caa16aa442caad0e6629a2408c85b0f3b21bc408476f8302135c49384d7012a024c0d7857503261dbc74f8ee702f6255a3b7c0951d95) (ReplayFast.packedGroup 6 0x212c30c501b87d200b2807c4ef15193ff62de83de9fdf00f410380869fd303040a84f958852010c24983d69f23012404c4f7d88920fba7bdc4510151353e0248245013529c611e8d4e94cb1f9436448e38896017c05548838d5e0dfc185486f82f6238c00480988407080c10582ca90db112c02f80a490d308ec04d4839876620e2433c0532079217e21984568ee70b8c3b94857889a299242ac22520d1214e223905087870ecc1e143c787660f1a1e0c3b307810f161d983c487b70ed41ed43df876a0f7a41ac5cf1c450f761da83dc90270d7c7f747e7886629c23edc7e70fb51e863f387a08f271f9c3c947cd90be1f323eec85f10251ece3ee87b28f531f743d447858fba1e123fdc8690ff51e9643487a4903b20d440e4815906a20523ccc8350f3121464378850908f21bc43647d590de1f52417c82f110520de42b88368fef215c3fb47cf90ce1f3a414c867108d1ffe43388288c9b215432647fd90a61932204c7fd08111fee3fd84088ff31ffc20447cf8ff2102215ec7cf05791f363e682bc8f971f2c15e4f79812a024c0c94b2d8766165401a8b2c9ee310fc8074f65807e0f4a4f8c3b713e1221e14188868acb0edc2b24d1185be34420a9c09502a5053e04a814e82ab02540aa4157812a055a1fac3b907e90fb61dc83ec8147024c0514c2d81263ff2055c0930155280e16d8c2c82a302540a8446f877611ba1e8c3b707a10fce1dc83f287df0ee41f7458d877a16321e7c3b7079d0f5e1db83d687ab0edc1ea43d3876e0f4a054c0930151029604980a489230edc24840a788a2029a4a9c3b7140521263a6895283031c8c0c0482d909220b27b0c5c303dd3d0e1fd80889d0b1fac3bd4491808a10a424885a907ad3a0e2248426961713ec5854a3f885228fa4b4c44712d139de20584170a59353612490609a970924165484b905e212a5a0c6ff0c352cf62cb85f6966b00fc21483b7090a0ff41e84b318082073202ac05500ae0b2a596c3c50eff41342f940918fba1dfa047c08f001e0242594c3b70852121402283d083a70af4326901b0f95072e0e980150395029e049805d04a6029a592c2e305da03ba590c18305952c2e27c865a95ff05c45a747d1857a1f9c3e8479790d21e5a57cc02701e92bd61dd842695cb0edc02283d2945f02545174ae194ee2a3c3958a86880300dc201840108e6147c1e18825904a21243f74adf80ca00b2569cf2f02be3b52563c6ad0e392b0e36185f49513352c69d872b1a991eb654487ac9563014c01d8086955b0df41864aa99dca057c76549b792fe270413489b6954319542f585c90c652a665f38bdf0e562f8a54ac209025e021a428c8510c992a46082838103211e7e41a879e907b208c402406f907a21a4402406d80de000403648dda06e165446e4a8d817a04fa3cac7951513219c3f4481b90be206a542c1df04b128de3868a36950317ac2f4865a94fb003c00e81cc94eb0edc01f83fd07a529c621b84351fd129b611485f494d300a42134a658e2e158a531c70d0c61297e354830a94b7109c52cc3bd0cb5294617683a4949b0a8c07a4a4ba07620ea523c12f0595290e3aa83aa947f12142964a3b8f5a219c3db482390d2208a51bc5770ac528ce02980b88df7025406086fa945f03042818150944f09c43de880a943f00d42cc81f9107320e41e24a1b81e20d2407a4a178c7218c2509c4a70ab9283e36a86e10cb5282e02c83f907e1209e4218826940f1a443b547bd905e1ef2501c0430852124c1e84843905e210a2b2c04507a915862b284170ac127fe20c84210abd27de1bf8a7093e300fc1fe83d493db0bcc10a49e981ca279e17382b093c702544e649718b3206e2476c97111da419c57f49d78846104c24485329003200420449d38fd620124e6c37d0611271e1bc83a69387024c484477d90ae1df24dfc8c70e6222e24d9c2a5042126be12b81eb0c5926ae434883c84831c8c12049a7a14a0a724d2c09501260ddc088819089c7138c26f87410cee1f1a0cbc423012a106c04985630aba12a40cb499d86f21d241d649998846106c82383790ab9265626085669323024c1ba8a98931b04ec17f498185860afc0c8487980fe02ba43bc87910ed25c64768a8491c713c40bd813c91bf0b1c1d647eb90d21faa46ed04d07891e0e3fb88570f05236e414886710051f963f287e710e922ce0988088910f024c4b847c390be1f0a430c0d305391f4e43c87d28ee30e0412b424191b606043b8824110c2108c20d88e305d60a041d6898d06f20ddc2bd89810ace12f44934861812606043b8898911b6254c120841b0826009400c801110c215d444383d114d22aa48288b210e5a2a7455888dd0b9e2a82443c575012a135c46f816f0edd218604981810ee2262404a8193111e09042bd8527012606043b8898911b60084008888b116622b426b80f110c2221a4c6c28107561bbc3224989850602d24c2c09501263b9c765817b1d3d26060108011075606bc1a580f692db02541a28d1e923f245c48f82191225255e133889a91bb188410b48db8482148c2bd8241096a106c00c802509920fbc29184cd0cfa06043b88425012623744ab88db0d461bd44b680b5115925b6008802300320a0c31b808904ba417c0e8834f054a1dba46dc1810ee2090425a841b12a6108c2b3909f11b60a0414188cf9152)) (q (ReplayFast.packedGroup 6 0x400a8f6c877106147ae21c8456a3d3274c22b51e78842103c31a8606a3cb1dd443a4cd18ba633428f1c5d31bb947863e9886aa3bf012403551dd8092466a8edc04101dd4586020916101e147661e885b2a3af34a470a85d51c45475625983e509c9474e2ee84370f9d285e3868a168a9b05dc24d854ca3a312ac80051cf80b20fba8e6c4e9086a1fea29ac4b907dd14be297840f0a69472e1c08258821f043c0828088a39301441ee451f807e0fe443340d9a01e0364190851ea12313bc84851c7809e0f728e2c9d30785470e044808b020a080a8e0c451208946fe1fd808d098e0fba308c56d0391182630484110c2146f631291bb83d6171a8dcc50302a5079601681e505951a9635286a7084d441602183f7220946de30083c90b5546d61b78702a367003c00e81d0844308f411051b18d420bfa8d7c6690a2e1b228d6c349075146ae02f844b208946a634b8702a34f19a416c832d10c1469602c83ef098202228d1c72923430d941c74e1f8c421c7a70bc363071d384e1a789e89a5719fc4f44d2781fa2ada556c145155934967098d2b1a4e173c6924e139c2e17542e98e129c2f387c2e88e16a33f0d8c863c73305b61a2c863838ea33b201c22b519b8872115c3c2809aa333178c30651978d461c728cac4f7232711342135191886e115a204c3b508113dc63c28f70a31f013c7fecffd231b1fdc42f518b8bb618328c4c3850e41461e2b88452a2eb15e48ba51858d6e14aa8c1c5db0d6e18328c0c46f21d927fe20c89ff0aba0e1438d419f833e076c10f5143a2863fa28bfc4210c1545f6210852c892f11ec24390ec8907125c241517b8122115284bc44d212d421e8438778901b201422a47858f0a20328bcc85f108b1f3c40147a9845a177c2cb85f322c61ea442244099ffa177420450f5a1ea217c048c091101945de2ef804f0866217c4028803100e26ac3fa877d0be6409681283dea2eb1b8c295517394be055a3fbc7f7100d45c6227855ea2df210c8b6c80b08ad45ae27787faa04b174481247b78f021eda8b4c00b229540860ce902091bb0ecc46e51678a0606628b2c5e30c6128be0c48a2ea2c706740db5161817e0b2a81ec19d078a1eb410f47f9a07a1fe28afc3c50fe21fcc3d38091036e002c0354b2d8bbe2cb28aec6a90619406680c81b6a2b704c4558502180724082816d02d036d44ae114912a86cf0d9c1235159812201aa8abcd4b22ab063405251538b06196a8a8c50109fe44ea8a7c051087e0262204c7f70811453625583eea26f123489b514b8bbe08a410f50f982aa43e40a84867889601641f8886707dd40a602c83b907f6214a222c4452051452631a83aaa28f0b2412c5021a15a40b481051458d5e0dfc38d514386fa0552866c0372199450642386c6a27f178430c513d8a0e141489dc59d0b46196a89cc485226f0fdc1e8513583ce16240d3513180a602b46a58203226144ce2ba852aa26304bc558511b8bba17ca85bc03f076e10ac7b283d10b3a42e488d90b6a25f04d409682ca94b713dc21685750a5a14c4243847b0dae43b452d512d88821f3a895c5df206d352e0528d4b208944a6237865aa24f264c2ea8aaaa24b094c12a82caa247002c811512182623fbe02980ad1fdd447e0c6818f0595352e1c08d4aa23b00f402980ad2021446e2838426a233059c0608154a22f109c0aa86b1061544560df802ca22715e42954a4d82662932888c5e1043d443e22880a4a21b016c02e82caa1ef10ac87b510b808a103c28385050b520f5a27ac187164113ce27984f508ee1ff640a87fca213117424e84770f3a2062883c043220b10ac24683d0a20700740e7412b826604ac16550f3877243ca835c03b20d5440601e8089011a081c05a50ff82520b2a87ec0630595128e251846e892b10b437484950a6543ee2f19027812a409a87cc37d14bd43de2d390baa1eb07e4812500d8476067480650f38bc63a0a878c095018203bc877c1bb005943b62f385e50cb543ae07780f10d0a0aba874c60d084e1adc273851ea1cf07240e685a5056102ee01380bb03920a4c06b50e587be08dc2db862ea1c72c2c32d85e7084d20ae3fd882aa1c30edc2158426a1bf12942374ae588562b9286ec4a521b7030c23750d9804e0732572c5a715c92cc659882b08f0710fc2de824501f30f7c3c18f7081e703e400980f2a1ab10b42d2859f21a9435e282865a95eb1ba436b8b0b15ea196a86acb0b0a6214b436b891aa1a70f4c1e884270b3a168c23285010cb5426601f9098a1a310b4867c6e30c0d433623983c2a19301142d383d6a18b0dfc35787209a9f11146a74ffd887a3ff2861c40b0832182a860c23704d942fe24683d6a177178c31b860aa0a3111482850b98bce179485bc47d0916196a859c4b1022942be2558114a15b16641e250a78fea0f7a852c3fb011541b601f848d20d9427e33e86f4a107420c848509987f2016404450978e1a1572848c0bd02ba04f2847c2cb211b042c087802ca10f1e0404c50858d021262841c795209542060ce821ea0e71fa427787cea04f1134813506f8d0216b2836c3fd07a117d635e85f4a0cf12ec1f7505f894e0fb282cc5df0ff53a1674283c48f671ecc10f480180aa021a3d9c7b3100141460249028a09b068401644838906196a2d4c5a10b52196a825c473078d411e3868766a07b) (q (ReplayFast.packedGroup 6 0x1cfc4d28af1163625941b5928e8eef1e3c45e877714f21d245874777917a1e3c3bb8741161d1dde45e877714aa0d7c18d90c7162526be42e868a917b2c6c45e8a7906ca1e3c391809313c626bc54e8adb071a098c95e4adb8f1e1c8c3f1885d161e1d64589865f0d152a7616d82d91626136447a49e38662273a4d7c78f117a1adc3b28af114f22c6c34b8723135e0ae416c88f509a6131c55f8adb200a47bc4e1d06310d526be4d788bd14f2468c58d49af8f1e22f435b876515e22c6c53c83650fbe26bc43b8abf254a12e429e8ada935f2c6c45e8a7906ca1a5c3c787230fbe1f8443b8847254a40142a08313063625944f18a54917b22f454e89fa917b2c6c34b878f0e46025404989c306ea268445e875b04f62c4c12d82570cbe0b7c30982c90d16216443b87030e020dc429b929e917b0dd44d78279117926be212841b012626bc12d4a9d96362c3c1b786970f1e1c8c04a80930ebe1d6c5788b130cbe2a744d082df0d16216443b87050a6e150429e896515b60ddc088819a953b1e3c3ad8b130ebe2bc439182811dba08f48da887d10ba206c34582b905c223d454e84d1098a2afc8f78ada8f1f3bb41208b170f1e2c6c392872716262bc426a8a9c8f1f3bb40c0878f05d60de41d68eed03021e3c13f88bc8f1f1ddc3c78eed04822c5c53c8733162615b41a9478f9dda060404992c114aa1e3c58d8b0f05fa4aac4fd478f9dda090458b81810e522c3c3c78a78a583090458b8777109a2c6c3948a78a57f024c95ec0b5117941ee07e82d920f6385a95dc4d301dd4ae607f8120a55b273c95392aca56f19ac14e52b5812a05c449a83191dbd1f9616d865f06361a741c787e50d8d4ace332829aa5630b8c957c67f055d4ab6011801103a23b6a955c219139d4aa6072816c9e8b02540498f4b05f63d12953c22d1dd12a4604a8093152148ee332923a9e7f081c0e64eff9e7e08b477f52a58e524a8e34b8704a5430dec318529f8336259294ec84710b5431e32f90c691cf0d2c47349a5812a024c0c98423083626943ab873f0ab91b9e373853084c30b24130529b854a05ba94cc6a10e094a5e324849ca52b02541a7852702e14a4e31b9198a5230b9434181c305654a3e35085410e094a361bb83a885d30ba415850e585d219e415749db887e4392473c8e713b54a2e21284130c192c0e34280ed13712aee4958b030a2e2aea567c6ef0c190036006809a928706740dc492b9256144c28a8ace925724ac288894292bb14f42a0895ca51322ec45c802c938f0bbc3a289c6916700ec45952878cea1f1a942c23b1ee14a0e01e82a1041207227b8cf7110bd408e0ce90228ddb1bb432d52818956170c1654f9188863e423dbc23b10d21edc13652018f02480293fc41f0c6549f60c380c1222d49ee17583ac844317841105269809e49a442f5279817246aa93bc23b04d91ee62e78b90855b0b9c156421f844a067413687b90f7a1ebc405821f080a115a92fc05f1016497c42584070c2d417e223905ea46b129c91a413f89de04fa41ec83d0a3949d629984c90a6149ce20f802c908b211422951c184a24702938c01d0b5e0fc2937c05907e149b62c185c4a4d710e4024845724d302440354d4f8f02353a09fc2fb02be04fa933c2a50391499610081a10391498e05f812901e949862d2859f0cb5497e225880b1006212c3ff854b0a8e05dc24d80ab07ea08dc2db861ca4bb1bf430e522f8ad648ba8bfc40f22fd496e01f83d4a4b30b5414f47d186d21f42812c035100a200c40387eb0fea1df481283c4a4af10dc22c4a69812a141c1828a68a4ab47a48ff50e580a21e043fa90e50135494e0e681cb03460a9c32d525180de17ca927c42d084217ec299524d809e0f7a924c5952491492e1e188250a3149263f888430be1491e80a91a6a48b140c25680c908dd214e1dc83f710a5490e1dc8852a4831b94304523f89ee45d62169174956f0b4c55b44798202400a093c5110cd211e208fc1270572047a91ec6970e0148ee16a868aa1fb018487e52398592085291bc07f05e204da8cec049087201a43be919ca46b13dc223855ca2f745ec03452339fe21372918c027002a03d257cc04115f20742917c43508a948b604080b8a4570a141d5522988ba11da913c377243548964048454a4470ddc0ca82c307513a0e1dc8e82a4430a148eb521f8afe074a90ec05f08960fba90dc2ed0751486626083eea42f2d9c90acb610baa2d32534ca6902a9484e1fb83cea207003c881521192020a7a907d03b0439483621483d6a41700e48565209862e2f0a903c429007e0f5a8e4c43f23913e460bd8f90a407173c5f750878dde1bb42d54f5b82d603ca7acc6630d151bc6291867d0de13d5e2aa83850e3d358e6b18f570b2a3d626b1c5990b2e3d6a6a9c2c503c60eb4142808a9aa301141eb4c59865e0cd41918db898ab354418f8c55062a316218fcd5106320c7c6a94d598092421c0354d5198ae35441958d589aaf480c6b58d57062a358a901d2031ab20c846a9520386360cb46a851098a7e44228fcc0351d0a480a083c0eb23f1040e0838103005948164e98454a40700d403452019006115a437d00b0f02110c43751ff8b2a0f128fec635233147ee086802c943f0ecc50f51f98d0a0aca8fbc10b005947d634b91a90d9247ce423887aa3e31dd432651ef8a7a) (ReplayFast.packedGroup 6 0x217c92a8805006e26ac3f587fb1d7617c41e0850f08e24cbc7834f01a14e3c0478650a78b7a10cc42f9255100600048534f018bbe16542198053076630b442f9255100a00dc4d587eb0ff63aec81b85f1078208bc35b850f08e23c04783932f054a05ac1bb837d06a94ce62de8e1ca66f4c9499a8ee2a2db17742de8619109645b298bc10b262d292e11b8a4aa66b01bc42f4a4b8b2a177c1148a4b000a1dfa999c84b26314cc6480923a949744ac525914a80df01bc8955325a64a3b72997c5df206e08bc78082a502d6498c0799265148d4cae01e8053031a02749954a95807a014c04e8a9509e94c969928ee8a633178498c47d5807a08243ea532d804e07227adc2a51eb54cae54a82caa653063c993c25511c54c968149321a642202c22b84351dcd4bce227818925e6055a80bc229202d4c8e2e8826ca643210c895461b847a186a98fc255031e30b23eac2a303911f2e3ea87caa63b03040b291daa63713f40a952e18a064b828e5c86d239646aa98cc23d0c314c5e1be814b0329059e27e8166a23313f488c5275882e102c93a5315849a02a41bb828ca22b071c88a50d980264362989c2050546072a878c05321e145560ba92e102e1016e02d9154a6230ee41ff88b0a61f103c210860ca61b01746a5524f885a1824927860ea61701f40475091a19a1e548484feb886e10d47f553098dde18228fbc5550ab613827e7c56b0ae23f3a558c599033a2a72433c07d015a46ac126844b156244c203ec0ad23560934436844b00a6082c433807d07e20fbc088900090cf082c05691ab049a0924436844b07722954029886725ae0fd42d791f6a223067488850e3885a438a983c42d0c0e108429552bf88164afa812c433009e4092982c5af039a081480053038c76113c12885e314c54c0627887cea25b13a42f0912ca5ff081497152fd9fde04d48ab52fb8416455e2278053015a455a97cc10b020a476a97bc0a50306352a97ac56f08a94bce00d80a4a5e303040b28041054a03da977c50721ad4bb64e9845aa5d7103c93ec4210c1d1bee402922e82cf024c37d816724f94ba6252865aa5cf005c01581c8a5cb113c05552e38542072a970c0c102ad4b7e20584190c1d4b7634182aea5b7193c32a85b0a5b30fd496bc11105954b561a9814506b54b4e3729196a5a30b8c94652cf8b324aaa5a0c44116814b3690d8290a5971bfc72c51f780a6024c101807d23ed4b2633d85b0956304a455852c78dfe308a962c3c52587274c91752c1854a072a878c0ad20892a7601c8a9ca10700dc8414c59808243c245ec67111791e3e333878e8fcb1ccc3f2431f98b20c7a8dfc059237d349e1698d26a33f197c8cf51a587f646923bbc6670eed2aee0ac8abaa56708a459651ad85c646b2859c0612165412e01b904aa4c700ec93152a585aa4aca932c03d24c94a661b292a4a4b30dac94c51b18cca496289bc36b2361128e27f84a28087010c89b500f82ba403a3bfc77f07892c0e1a48b02a5630d2c958410785ce041a709c67f1c254afe20c860ca57b274c8f54c2988724ad25f3cc2717ce1ccc61452b5a56a115a567c42d159d2cc659881caa56b274c1e252ad8dde4892955c3c513a6464294fc4e90a9120368e6880ca52b1a0c2d5494b929618b279fc03d1e7d3fce2c18ff2a0d70fec83552678082499a37dc1670df54a3e1fc8f64a49b10cc9265251885a1bbc9128195226713dc899522589fa05a42995169886e48148565011807a4042891d12f01193d0e02c8f42888b448c222423b90061e0440287af047645a44345159882e02923fcc4410ff144e606e802ca193213c43586c8a17f109c52cc3bb14b141360fd87f32071100e2018454a05b494442f47a980661ea2806c03303ea49a27c5c05f10a53e262aa871c8f5307e43d44d2b808642fa58dc78110d12c5e28d843520664892589c42b21912c3e01f83f907a12bc60fc803324d52b6e2149138953b40b41e2406b83ea08940248033153a01aa55fc15302ae03040ba44438886026254ec7790f021dec3d7900c8fe745643f94a7989d244b252ac053015a4702515c447089a17124fdc0c1029d278e1dc8063209916b62d8842b0b590f361e685ab085a12624e7c0951f1526967c4817b1f59268634e86c892db19bc14e4965812a24d65548ede91eb14fc23c48bd81aa144c91447df8d0a03ac4f3478f866217bc36347738d0a03ac3b94777866e066e0d9829a832f02543c787230eee2c5c0cb83131a3e29544e78317063a0c8c53c8a2b126a1d440cd8b031a562c4c43e8abf11ea2174130c2e11eb1066e04a8777162e065c1898d1f117a29520cbc777162e1e3c54e878f0eee2c5c4d086e5032e29544b692ac832f065c53c83650f1e1ddc58b89a10dca1c8c04a809313c61a843ef87d310ee46c494c87030a6e184c95589fb134a25941c08261033526963bb8b170a8204ec5788935252a4ab24d0d2bf032e29e413189a10fbe21dc04a8777162e347c52a835f0f1e4ad42bc8af1134a2a7658d873d161d26963c78723253214dc2a08f7912c9065e3bb8b170f1e1d5c39f8af116362a744d2819712ca15047d64a9d8f1e024c1d092bc93c70d7c3bb8b170f1e1c8c1c782db16261d3458749a1812a1ddc58b8d1f14aa1e3c391835f071a0b5c16d89a11626212458748bd8eee2c5c3c787230eae))))) (q (q (q (ReplayFast.packedGroup 6 0x29e452a8ecb0bb7366c1d9920b0fd2176c980842d0dc6462a53cc22b1e2914ee1038eda892b1254103853b1db5176e1d98a78892b12542ed824d0f63092476d912f1fdd1256227843102d202b452a8495241608ac3f68f17100e4ebc93a4495889e10c43d8844f00720ecc86192bf0b1e0f143f4849514f33b9c4b8d12d1dc9125622786e30929250e52a8eea8bb7112c2278a5500a602b4051828b0c760a1c24a83771db63fbc01e8105260a3534897449588621eb20dcd0f1049a44c20b4c1692242456c0f88ab11db505a652a8169037244747f784d709a24bf41d98eeb1dca0a3c6bf84731d8a44b44019256851f15ac77341b99db629540dc90f1046e4e5c77541b99d6e29540b4844f1dd63b9c1d985e11dca29e4866416980a602b40b48fef025a04d46a5911d1fde134426b8207085a02b420b8e77267a45d43778e13039617fc14792cc82d33b6c0dc80ad14aa14ec8788237049209340ce8495272e44bc0478ec702d2176a29dc44f08962954218853a8f6318ec3d6c9d324e9176e78b829912e114ee01c83b31dd63b8c77385e1241616f48b487f10fd2212c29d87ce892b07c454e41b98f5a3b6c52a90f1046e014c05680a5092a13dc02d8039049a10b404981b924a2250c2388277078645643f889c50f62109c2ed9080928700e456793090bb6163c81e4495849a08dc52a8195020a250c94687e709294a3605683fb2615366e21b84351e7112560ce83b30929250e9ed8d9a892b3bac24a8ee68f5b3b6c3d68039241616643f887a726f6014c056824d01460ddc14347ad94aa10641df87ad046e06e43778acf276e09ec2c792db06220d4c1498942837316640dc47ad889e00e420c843100a602b40518195058604143d6939d276e163c1e287ed100e49d677692f51dcd1eb60b687ad03e22ac23d6c08f24ea1b8c9468286837300e41e287ad03710a3e02980ad049a028c1bb828e9b37444476b41b9833a44440dc8ec705323c5a683cd9b1a0e174c6ce53478c1a18242f285b0a1d74d1c0ca81710586041487547b386b64b540b744958bc21eca244c20b091212549ee9263040505a6377842d244a13240b4515980a602b422780a500b64ebc52a8093085a13dc8ac857524a2021c25b80170aba109c2f3871aa7bf1b9492092db0e421d9c26a8762892b05ac24a53dda5ba4abc30451598dde10b4029812d09a24cf49289158a7b71eb49055305a4da4c129cec63b27394f661bb810503294ebe31d93aea72f4e5c90546ed86fa0c420b4c6ef02d11b6e36d86eca7af32546628729198d4f567118e1d0ba634a29e9d3d121b1459e8b38154995f310c65785d3196525a627b8968a7a308140ff82caa79f2d342e88b62a79b0cfc0ab4c7d853231f29e5c43308a94f2602c83fb011a1f1c27253c79f6615bc7d653c58f2604829e1c18505954f06125862ea77f10842994f5f886e3d7a9dec23721014eee2c790ba892b1bbc9848acf261e179424a85b0a773297c304480182522002976d2ed07894ede377842d0c1d493e377924ea76b081c835c05920d54ece145829106ea414c90d53a986f218c2125c24b27514ec60b28fe8a75f0e8414853ada5aa4eae1888352a2b702b48ad53a9849e0b2a9d3d11f274b017c0ff85c31a994e8e02082a52582499c01381a320b603da9d0c8770e094e7e1d08288a73b0e84146539b8dfa2a64396872f18194e662848426a72f1eb488853958b7a185a3d9c4f10f654e4e425880b232129e653c87e8a7231a0c4f343f380b20fca839d07321994e3e87e84b107e94e362ee85f0a717009c00a80f6a7130a8c87e538788921dac3b386910e1e4a0687e83ef25020fc29c2d0fd24854e0e21c9254a7030cb45cc537fa5de055a9bec5070cb547168e28456a6f707c48b1491b890e246a0b4c4fd02d214c298ec2a5263902ee00980baa6f30be488c5347817e4d1a1a0c3730682297a526c04114994dde21d9300a6eb13d44715373877a068c016537189fa055a8f6c67b0b65186638291ed0ae5185e21b86188a7714ec30b536f894e0fd49b6c62b0ab94dae17182ca953b166454e508389de420a3fcc4f10ff14da602f844b07e24d9e8d581eb23954d9617d8220904f123c15580f48c33177430c45f7904e17da9b1c49b02ee4a7a9b0c2a301e51dfe116877ea6a34d44402535f8b7a175a22dc57108b54d7638e8632a6b71cfc12e5205a40a43329acc7df05624d5e33f852ea6ab1d7c1d5535386f21c7a99ac47f26694d462749058965b08bc596534f806a49529a6c5c307e94d2e21a9254a6930bec0ad8a8ca68f03040ca50258866409299ac0c30945409681284569ec74cd43bd44f389e63d8a41cc3f50b6e20e2536c5df14d93a2e2b58e8aa68b017c9a1c4a707e91ff622e87fd24514cd63f5920aa5671c4c35a4e6d804e0742287c50f1db9292e21992548a1f3ba4525850f01723ba48d592b3266a39b275dd12f010d04be0978ebaa683130c3b25021844a40828a3c2c7228d4cfe062802ca67b135c268852aa67700dc92a513f8b7a44fa99bc5d5183d4cbe60f93258ba630628b6c85f13a7274c905450f8a1e3ba2853c20904020b2a782c16502a93c0608282ca9d770a8c8ed450fa64a4cdc78284330a1e3bbc01c92548a1f4cdc9928f0508663c0411b850f22da3c32287cf0504aa177c2ca84330766) (ReplayFast.packedGroup 6 0x44846f951d39f5e08b47784ff380b20fe401f9099011612ec7f983f2a1c70edc2ce90e2a38700fc1fc8059011937c637e8df09bd71cb46f54a55864229528cdc2d91c2d1eb61db87aca32b0ed49bb48278082209a3f2c35f0fc9408e1129022a2e3167c8b8505185de41428a1c0c12285320e3388c829aa707b46a95117812a445a8c6c44124bd28de2818189146d22ce1fd88b281f30144386844d0c6218b411b85b701f12c6e8f5804908722c6c4014a17889a285a8c5c5bd10be4616999880aa0cf4a3c92d840b20cd274e4e98456a2f700e42cc92ec904b0f14412851ca2e3068c2c6c5c10b1945a61fb8ae49a9f46446a78802a03300cc80c91dea2b710cc8bd494b9296095a8acc62d12962b1a821c6252085455e21c92550002466a89fc62707061c6a898c0130036022a6f8d05d224237c212fc38104bd448639691209be31c946f851218e66397a88ec38125ad446e3938de89bd71c943958dea850f44441438fbaa22316542cc8efa92e3141c4b850f189661382204c4850812168c2ce8b0b22e9434e1db800f0032434a875d0290161436e8aa91b8a16f025485b50c389fe1404210844d0e1a18d48fe860b0c5a1b748a950918dca47f2837d28f20de2c3a840c05325c916260f385890b9141463ad86929f7305dc24d85610a7e3eb2641c2d301a60a7a62ad2bf0c610c7e62a831f190631e418b8c7a99070ca418e8c8298ff3ee463f503d80820a940e84fef9e263af40ae8ece97cb1c945f24fd9a73630427dcc31d066a321a2c6c5e50b1914d62678534985f30bc2668e0a9f6b41141c080a49f3300f40e682e5214e015499f4f15885a1b8c8fe4a37889a28da782c46b021a032a373c5790dcd110e02484429df346349264ef380be112c1f84ed7a3221e148284ecd8bc610b48ca4e0980fa143a6cdcbcf178a0c545ee4a3b947609b26b9c7210ec128ce2288c2d146602a26a6c14702e1352e0fd926897872f0c5e6832117c934ae8f490cc964310b48794ab190fa206c24f4a9d84a211442f186370c5d29e628192f294b732641908c8294ab19ac4d04a4b806e292a4a1c05f089607fc102894292e303041828f049287447c1ed486790da09f44714837808a2b6a2c3c5870b8d20a6341865a8ff30e1447147b1886e4d3a126c4f505960934055477f8b4e34aa37dc21724da16bc0e645f3818205c22eec6a90de9175e24d90da8a77105c2994539a39a1bea24bc2e726b1122603e8488892b140c0c49170892318ec2044489a31e399221ec42909220114906858f0b4217c45859184881315e4371842d260e125c30343db815609d4052427786c227d20b4c18925c1043e0608f04815b13bc027843d081101f603e911d07fa09da03ec94300fa014c056827707fa22ca03ecedb07b601f40878053015a12540b490452356028c2058f191e5200fc1fe808b23860f4c53c818706fa0ddc948848882d302b4087849500a60924126912f02d24a3478c4495821e014c0568a5507b216f424a90450816113c770803f07fa2cd4045808907a23b9410b84cd051e382224ac10f00a602b4124824d02d23b82244c35306a21bbc0b743db815a09dc28f8ee304ee014c056851f007e29542de83fd0116085c6b94169807e0ff40b44277821e3b8203ec07d045a3b6a03ec07d1db505a6897808880fb05a42ee827703e201f42cb85f3107e20dc9af8ee284ef00fc02980ad07fa022a0dcc22d1de505a60b4822d021e3bca0b4c10f02d23bcc2ee8597223620ec81d81b882d3043c13b844f21e208dc7cc8597223620ec81d8829272a05a213bc27722360a1e2cb8ef284ef10dc41d88430fea202c7dc8fb5076a474c92b85bd0a720f6a105c9bb036227420dcc0ad277a46aa0b4d1111fb1043e0dc912114aa3bac08781691db506e64a18277049a092410581b900a602b429d8eba84ef3adc029810f041602b4822844f082e102c05191ab037209dc0c38183040600dc2ee82871dce00dc1d991ff12e21fa2143c08b010e134426b8417081614ac35b924923fd09de01b843723fe16543f887ed10861db4403938d24ae49d435b8569051e3b94298816d07420a1c0f882070bae16f477a420b837200f476d410f821e3ba202dc44f00b506e652a8eeb021e3ba40b4c0390b3617743bf410f821e05a4433849521e208dc1d98053015a29543d8820704163bf477a92f722ae17842de8ecd0ff23be2087c1a902d200ec433849521e209341248053015a02941df8a550f62082c1398277021e122427a915703711eb61de840d083e1834964860a83731f9c1df81a921d64f7c3d6410f8076014c05680a5021e06e23d8d15b02d31254878824d0f6205a497d8a5a94f308ac7884a5b80a602b424a80a502d206240bb8a5514f23b1c76b909114b63cca53cc49521e205a411b902914f1296e02980ad092a02940b4818921e20934124809314b64564897808e94b705b452d4a79886e482c3f8884b227e3b8a2edc039259d05a60d4849521e209340b483bf00a602b452a8a9d041609cc13b8d4b0bb62ac497b8d4c8bb7295424a90f1153a352c13b8273041609341248053015a02940b48b2103520efc7658d4d0bb629e26a6d2410dca4a4496d93aa953b295454e8d4b9b361eb254ec0ad02d229549d78a9d156308ac78b4a9d815a05a431d8291074612549d7805325ee)) (q (ReplayFast.packedGroup 6 0x2b40cb87b907c23054022920d0296354420790d902aa2ea21f0c58f05ce09e4142808114fa30dc61c813722721ac42c4936b07c20ddc05580b0987330e45974c15815a305400a804123fd30563dc84d7015a163c0e681a121b21ee40cb814b20a6489c90d837906ea4ecc60a80e502d9306e31e840b082218ca0b6c17526e205b260ac58f14fa43649b981cd0fbe053c60d8ba926ae305260dc5af098a18dc2b08c1b19d231842ca8ee898c33eec1178f0e98373c742ca8f36982b2ea473b8f4b161614b421686330c792ea649a93ce8f73163c8eb82850f711f263e48eb502be3b0a3e4c15b0f912b4e5698c3f189e0c9461d4ad38ac22b4c674833b0646345a3dccbf30baa2e0a157cc410baa329a109c2b10ca6032a0cbc58f20e202b63ef82e7055a4b7487292b101ca02b42098423032e14cc10987df256202b420982ad01ca108c299827f12ca222a109c965127e175448740ad85ce0abc32882ad01ca03a495890e525ba052c3ef80ad26d6414c1bc8ba904261ee42e485c7077244d489c83e923ae0f5431b91d3050e31823dccc37050a1ee45c58dd91992393c7288e5306461c947d94b8b971630523dcccaf1f66306c2e887b89837306c2ea8d410e4a350a109c2e7055e194415690e525ba0a0413f82131966021470a883517dd2ea61738ba90502084c0428d7499670b9c10980730b920ee465d4ba9855a039417382af0ca24ac487292dd175217241dc8cb323ae0fa465dd135227132ce1dc8285226a44e41f48b9e9753341c5d48ede815b0b9c1578651055a039406e80e92562439496e814b0fbe0b1405681dd0d6232cc65f8cbb1a0d32fe8e98caf18c132ce6598c36997730dc65d8ba9997e173c2ea8ba8997f36a463383271ac132ee90d863b1d223eba659c63b2435313666985d1189932be6578325067630fc2ea8c8e995f32bc1918c4f0baa3372657cddf0ba2345a630cc6106760c8c6ed4b8b8ba62e2a644d167029d31866678c89064a3182358c1e70d6102b61628415081a107420f853302aa32bc140827f04e6400410186070c5e02b452b89d1126e0c8c8e940ad877202b4554888c995f00ac00f8caf03de09ec61b4caf87720b142e28caf0c72486a657c41f081a181c5978c3914ae274458c8c51864a474a61cc5d51351052e17383730296496c1574c379a7a3fd472a4bf98a2e145455e46b183da44e20a5c373109a0b9c8be921b074a30e461b8a5f11060c2c32786550d2a0b2c9e88cbb0296007c02a805d03da1ac48e4480f8a2e14545fc46b18fbe15dc29b82e70562033439186b1050a1d6c31d8b310b560efc76f8811172632bc6288c43188a203c61e4caf86762df25d4cc491a120cec6a04811996630745d48caf19a632fc33482df024e20443454ba986762ea2659c5d3184a34046598cdf198631cc407c12706de4e844074d0186762eb25c6cb8d17de174c6538db31c5638047068d771c5214541b786150cd2497a5c6cb91171a343c6918c411a5a34bc6808d2106de1854289865f24bf0cec8fa46b181620a2a0a5ccbb109a0b9c1b9830b05960e9461c8c370612052c32782b101d2278c9e886b10caa220c90d917d227207bc20a8f630c6217127b1c63924da2cc265dc2e706e60c2c165864f05620e949e886b10caa297c8be884d03d209ec5989139076e103465bc60d0b5530e692d89e8986f497c1b98c371fd20c2261bc417083a3d8a61acc35186e32dc2a28cc6986f150429f8cba986b30dc61a853d18714a3602e8249014549d602e9138a4bf0b9c1b982b124b7193c185525197fe2d7c2888b5a97ff2da45ff8513181d317662f8c690a223172924c4c507e212ca8ffc2e7056204dc3418f3ea3930dcc8be8199262e0e9402e807d005a010409b517d83420b2a8add11525b944e6074913883bb07840ee51418d3a0dac8d4887b0452450212fc1df013a097a890c6a110ee08f48da511d90be1fdc8e444e389c6157288bc62704b1434e2f58426a17f143c05b50698c4a238a7b1c40f1ec51e0e0288782a0bf10e411d8458a09b10e43f487ed0f021fd4403914f239214fc22a41dd83ba00b2817c6ab0e313f5e0b5924e9fa7111c42983f721a6018c2c3905e9f2f0ecc8964f8f812611448174f4b882245f274ac9f7070a064c0cc8ac702160552749ce951fa207ec7494e9583ee07e474a4e918b2e3e5a056cfaf0b2e3f547c78fd71d2202b47e94e4d8b0a069a71cc6590caa142269fc64f0caa16ca2c5c02b034e196432a858b273134f671c8d3d0b9e34fa71cc5d50ba6393269bce390ba634da4d2c9a51e953d8e184830b0182141c88b4dbd858a0afc1064d5982f635626dcc035209936668a78785279517ee36b85fb0dd242fa6c8c5e3089a43826c5c42b161d3516027915a890f121c899408f811e022c02b912e84ab09546164b079ec6477a363c69d0d8e478417f46cf83be4472365c6cb0c8e1b3a576c2e505950e561bb819887231cec48242b7872a0adc1c84ad78e8244fa4d3c2cf134e468219acad7063a0cdc19a8c9095af2b5c63c833b1b792b5e1928323190125e619b83251b71106620b84190d6925863968d4492bb25745838ad70a8a25824aec95d15da14fc4bc4ceba0d23bba674cce91b1633ac2a28d9899d33644674853d19e1364629f85411b21417618b8331065236f26f8cdf120ba) (ReplayFast.packedGroup 6 0x328e1928c5e993b018c224934c990b1cc466c41ff85ce07fa60dc9fb029e43641564c15834207325d4c40d083a14b23e4c7c91fdd2b7e7998f2f258e3cd2552c75b0ad90f264fd815507920fb219dc411277d0c8e19d8bdb06462eba19dc33b064e2e6a23cc54508f128fe6558725194d285e6088c030a8a2dd246bc3f307de11242d74885993a32a42888c9e82db109c1de8cb2815b052c3ef82e702da19e42b684db09b20ac44f4839b20a61d6c3a8852f01ba02b4652893502aa32241e4c417261902b60b682e70cf20ac40989089015a0b9c0b68679056203a42b6905303420e6c9e881cd02620f242c188d70d620f861db85aa879309e49e8906100ba02c20e0cca9190a0c9462d416d85ce07040b6828507920ac409b86830102475a1e4c88502da0a1413c81c1015a052c3ef80dd01ca0aac50b8a3f07c220441e48c1512690f26074816d03820a140568279110a0aac51f80dd07910f8615580dd01d20f8483f81cd034216242d78b8b0bd10f8604080dd01d20edc1fb8589211207341f0802c947f03a43ef91d7154a4f542c185ab076e0f44358840b08222e2c31885c6942f02b415580e501ba03a4442816d050a07040a587df2232285c51f91d712a641fa51fc7df029602b40e0816d110a03a406e80e50556446450b84d70a5e28fc2968423083a1a9c35890530de528fe21483c8942f0a149ea881109ae14bc2628a17147e0f2250bc6a709ee1bcc1cd873f032a285c6d18de119ee390456f8e3a942f285c2e98da119ea34dc6ee8adf1c7d285e6858d391a6e345456f8ce4910b05b414282e7110a0ac449c86830c1122160b68285038202b43ef80e901ba22148eb8aa527aa235e056859f01ca03a406e828504f2052c50b90b111ae1ac420e8154942f285c554c9e30b8d285e2e185e308922e2c31848d784f21bec85885e3058a07b490d8a17032a30b409880b0910b2c4c1e4481199ae334462547ab8c1a4c3c8c043ed86ee10ba1e4c08104f242241ff80b113c6238c829922682db07040a587df05ce0f243d5816d0d060ac44f483ed110a204491389fb11ae328c55485ff243624d41bc84c518362e32554c7df0f5605b434189e907da22144088ca30792235c91382e70562052c0e08aa917162ea2651c52f128e195427d91b70a592ea637b89fb1752306e4fd84c5126a2b4c5b1c5d316c52ea62628935171b158461a8fac95530b1490d48d78d06160c90d82c50b8e172431b88d690232214056816d037e1a0c3d581c105ce18ec40885831ec6235e1fb85aa902302b40b686830f5622141f687550e920e6c39182e705622ea41e481c1029604c440883ff21fa41849b54811898a0b9c34182b113d21f7c29780dd1dbe204460a8aa890231a0c15880cd077e235c4088b8d182b442c0aa4b8d8d060ac40ca93350b51204629780cd13f62b4c61a85d31022307434e8c8a91af14bc34a82cb20c201746448935032230d44088ad2910b0fb4056816d0d0627a417382b1038e052c5d487ab079207043ef8ca30dfa221446b921b0e461d545c648d788360ddc1cd89fb182a24d429790d511ae251a60acb1318360f42442c3ed05ce05b434182b1015a071c0df87ab0fbe160c65d8cbf058a171c2e48c150c6e188c44283ee997f02b43ef83ed02da0b9c34182b101ba071c0df87ab038232fa651cca30f5532fe9b5858309ba486c7b1863b13c6221644285aa997707b42e483eb09b9328e5fb83790e92486a20dcc410ba6328a1f6c0ad02da1a0c17382b101ba071c0a58ba90f560f240e087df0ebe486c91382c506f2106c26b81310982254465d85830b3e0fb431e844908a2019265dccbb0b5525461e889530816103c4a84cbb8bf217fc31b85c71966105c1f6c0a907da0192659c46f0d6a196a20dc75f24360de416282e70d060ac406e80ad038e052c26b84c108364dcc88a841d083e296435a8c6f876e30662ff85aa8837106c81f83ef2161065e20d84250c6505b60a580ad17520f240e081970fbe29f40b680e901ca07340d08b8b182e306426b8d250b1216bc2249218983330245ea872b0d4230646238c6f195a0b7c2e986630d16332442c85af10ee184c8da4c19a0a63ecc1918ba697170de49b5416d815a070453e82e7171605b480881369717489c82981a123fd05b61738137015a070486c819702963cfc26b83fb0b1205b40a78b8b092e24d466447ab9752070414541fd85be07f43d5868a982b03749b99139077217222e5c07507d201947bd85ca97530f240e0827b106a4c945c7483586ea07ac9b543c9879209ec60f43c982962f641e48bac885f32240c843e18b061ac41f485c8879308645dd42178c020f2421741ff81ca04da0e0c0ad04fe070c1408c13032f065c0a580ad037607fc0e0820704fe0a042c787df05ce04dc06e80e507c2085c5f884d7098a2bb41bb8379106a2d9c5d68c0d180a2ddc5ec8adf86463ee241ac3b90b9e230c80d8c188bd31124318842121be2a0210bc2e7026e0374139828107fe1ee4800821711fa0de41de85e90c62106c2288ade8f7320d470e43e1840e0b9c09b80dd03fe06ec0e083b71aa20f541fb840b082600b4032931515d9065e2c780ad032e1ee41f08c15008a0fdc5d48589039932be4f8813697531f7c2c780ad032e1ee41f08c15008a48345d48c6181ca05d25d4c7df0b1e))) (q (q (ReplayFast.packedGroup 6 0x10d44e94b758c3e17a401681e71a49290e3638879826202e2363c1e100ea0d2c2f492df0c120d2419e831305ce2a9443c8a43249e04dc07480dd054a1b1c1f68b6d80ba0f9a363c609058a172c2f6880f1d262d345c98b8517222e245c08b6d0cc61cc41b4813b0d8d2c4e73481f91ddd203e407925095a724a449f89af2429290e43c82e7136703ac09b487983c221e408381a1007a073243cc0750696182417382c510f218d41d649af9e6a0574764493f927e26bc09d8b5f0e622da24d7cbdb0e622f4a49fcb750e622de2494cb6717b204ec5bb487980ea0d2416282e700aa0d2c3048aa50b9607842f492df0bda0cf418983ad133a1c8c0988879208a20d44948c1507ce0acc329865d019604e449f880f131a1b2c60e8c250ba62e4a4c6c87110d621743e9898d226e309c5ca8bd5180126365ec8b8117aa2f4249fcb6916aa2dac1b586c6925301ec692487985ce01d41a586090692078416285cb154a493c43c803d00f6485c4078b9f124f3c1c1128ef690f304c403a834b0c120b9c162834903c2172c552899d249e015419e8c1501160acc1fd84c50ca217143cd802704b607ba3cdc3ed03c6285c0cb880f1f85187e20984250c1d0f9e16283e68c33125c2cc8eda8bd3103420f860e87cf024c0f2904487af10ac1eb43e380ba02920f1d2df16e649f42b141e180ea0d2c304828125be077c0f083e310f2078c1f38085154a2fcc9018bec87c7411403f83e28b971d7c1d643e780ea0d2c30483e3850201d417389b3026d02b66678cad0a2232f203ac2e7015a01d416283a48647104c20681dc855b109420f81dc84271a5c2a083710c3107fe1b4898c838326bc438414b8a820dc495140a9864e268203ac14b171633d41bb832303fe4aa403a856d098e2a943ae8751171a329c632407583fe4aa41098323015a0b9c03c80a90826103403a915b055901d667a832303fe084c95480ad00f20ddc66981c1032e01d415741c185ce1f7c0a5832303fe084c9548a43015a01e40548cd30d064b740e084d70a5e085c2f441c1988207046368c5b04ca3e7a03cc2e7041e415403c8073010a06ec192c927125200b2054c1ff25520c8c05680a9055b0abc916921680eb01d405c85ca832f065c6268ccc832f065c62385cf1891065e2e985d5199102a60ff92a914861f7c0568d0926aa14bc109832319ea0ddc6698b8b02960b9c96e82ad0c3e065c3cd893f00ea0f8c05c80a900ca0f9c5c68c8715a6174c6458cd5064a318a1f1c3e307fe2c4c31f493f85ce1a0c96e81c70fbe456c9b9841d083e1314659479b927e1e6c487419785ce4b740ff821319ea0ddc6698b8b015a1f7c6908d231a5a065c88a4d2d882a49fa691c07500ca114405c80a89a431a0c1dc84490c6610942108a81222a0f9c237461f8d0642c42c1904107720fa41f2861f22b6108c65942ad85ce1a0c96e81c7015a290c0ff92a906461f7c1e882ad20fe41048fe83aa9a1307fc95482130646334c3ef82e71a121a0c2f492dc9a2f135c1e84d09a3ae290c5c580ad09ae1d841d54a43927202b4521813120a9290e3ef8cd3064607fc10992a90cfe0b9c9578939148617a40748b8b102241c45388a7d26e517a65c581c3102242c42c185e8948702b45214cc596b6198c5b340a380a6028a653ccd9064a3232651c2651699321e6478cdd064a319a630c6630cd2337260bc87724b12f5616f8f5894e317242f4c5e90b8d106e398872719bd0d766438ca319890ab620d8ca683ff33d41bb80ad02961f7c0ff84110842054c70983ab222631820ffccf506ee0d746698b8b015a052c3ef8a710816103c0a981571c2627a407281ff00360eac32e86790d060ab4055872302ea142c2bc91750ec202d486c80850c7e184c5fa8b9f17aa17bc7d782271e152f565ea8c17064a47d260dc8fd0f7129c63ef8a711c26342460d8c609a1302b453883ab0af23182619c5c91a49306e27e852a94e302b4538935518360b9c0a58cf506ee27ec15886830cf20c8c5c58d091a2e48dc6558d010a8230ca68bcb5f169615045b54d099836052c67a837702a627ec3ef84fd127246e41918d06855f0abc6504d07910a3f0a680ccc3197a17546224c1b829633d41bb82e713f604dc17389fb05621a0c0428c1a94e3334c0a58cf506ee054c20b814f00360b9c4fd82b10d0619e43288939171602b431883ab0ec2135c2608d00864733d41bb8cd3171602b40a582e702b20c8c1d5875f0eba29c44fd814f02a60ac4260801b082e1084328868309ae18c4680c3ef0b9a1ee63dc8e1494e30c8c05683ab0eae1d7c6698b8b0fbe056449a833b0a7618c4538842d0c1914ee205853a8647056467a837719a62e2c056814b0fbe0eac19189fb126a14bc7a58e770dc61d543188a719dd234041178edd14e23baa680cf9f045229c47d84c079f8a3ebc0af8f8c892f125c28985151c65125e71785171c790c8e0568cf506ee334c0a5893905ce0ac433c81370ca61f7c191808109ba125c7f888e30169125e0ac849723721f22191c7df101e056424b832297ff492450b8f2e86470c8c789480f82b2203c5ff4b7b9a62145c69d4b738816103c2b14a17942e301c5bd853d16e5301e29f8541180d33d617380ad0749334e05682e706ea0e9265fc257221e096265dc377032907a61ba81e926d5084e17380dd0425) (ReplayFast.packedGroup 6 0x2ffe34e81ff23c202a25d1c3a10ad9270e60a82b291cf0e642b6487385ce19e409882b300ea1e6c2b68399214d01ee26d807506920d2c26b8873101e01ea1e4c3c912564a3203dc07b10e6131426b816d002a239c09889f100fa3cc47558ec31e3610e499d48e791ce01d4173813701ba0d241cb816d002a0cf41a5831326d60f2449589c3172b08b4798492b87da0654227930c91cf01d41738137054a05b47cd487380ea01ec1cb83a1098a135c0b68015067a0d2c18982e7010209fc1428137019a0a94495936b172a21cc5d188e71fb92e8e189834b067a135c26280cd10e6165c26b8fed11cf239c61b8c390d612e5603a82e7026e05b41528ef7045a05b400a8f30925701d4142827f072e0e8403a834b069202b45c68b7b035a0b9c09b82a5002a4dac5ca892b1f3a17bc5998e5b0d6234f25caceff1df62b4e35e8e4280f748b403a831306960cf426b84c50692203c03d8b8b0fba3b740b6801505ce08c41528137010a43649b583770732158450b814f15a63e4a3eecba3175e2e6c5d28b9516f22ec4435853d182d01ee03a834b0692135c4078edd098a05b400a833d06260b9c16283ad0e4601ec1188ba717462ebc5cd8ba116f21174333869d10e243243ee859108e901ee03d807505ce0a9460a8085026d270e5d18baf17362eb45a78ba1174a2dbc34e8731235e270c47a4bed888e0ffa5e8c85d0fba2f5491482111a0921ce6cf8d811aba36746c98d8d0d3a198c91487310d922054439407b85ce03a403d8136892f0d241a5880e815b125c0564b8d98ba2f445c68d9697a3145c28a8d7e96f72f445bd85150a22310a5e8cd351a76144c6274b958e621c9c6d542319e6208c477b4b91821e25c486b4b7b96f631125c6c5131b0d2de65d78b9b175a197c4d04425884a49ca5bac423083a00b2363c0530155196603a82a50d624dac1cb8cea8c3f323c10c8c7283c74a9c76d416d80ea05b430f84cd06960d2429d8015067a0b9c0f180130036009c06e84d90982135c2bc857507de1b1c4eb81530196194c32c82b31e7e07343228c1a93af0ddc1ca807d07591b1e27e84f90195078e30f84c10c3e078c1bc816d05ce1d2c1d68b7904062e2c3638077182a275a363c2e70262135c36341e380ea05b430f84cd240e005417381e30cf20a9c5ba4b7980ea0a9c17380150c3e13340b692070cf22dd626b857916ea0e5c10191d7050a0a1c5f64b75875a1914162820f23ad078e03a834b0692187c266816d06760cf417382a903c6275e09882b28f73104c3dc41e38caa0ef432c803d24a6078c03287b9884614ca0b6c0750c3e0054173813709ae0a9426c85790f7205b452142a9961632ca0b6c07506960d2430f84cd0a760b9c26b8137067a13642ba80dd054a13042bc89d70f720e5c154833b26d634948eb86b11c3e103420e816c8f732a941cb828120021ee2552cdbd0759187e03a834906960b9c29780eb0c3e04da521c64523ad187e03a8349069614bc083803d0c3e26561008c148c3f01d41a4834b0a5e041c01e80eb097611ec26984d1132a105c211841d09fa032c032861e932b01d41a4834b0a5e03ac26884d308f612ec083833d0a62104c206899502aa054c01383771f312656209840b007a032c0f1861f94fa4dcc1f78c3283c710342098065807a01cc877401580ea0d241a592eb002a493c21684cd0a610056032807506960cf41a4801525d6054c1bb936a815f47cc382406585ce01d41a592df25d600545c58065015e187c3048aa503c60a1403f80811a4a20d449f41e380ea0d2c00a8b8b015e0b9c96f92eb03c6187e1bb92d70aba06520f1c07506960cf41a48015171601940578609154a078c9b58399072e04c430f8085098a2b4c50b8ed4927f02d403880aa8d8f1e6c159461f80ea0d2c3048aa500ca0cf41a4801525d6054c30f85e90d8e00f43cd8073037600b4494cf050196119c26e479b807a29f404546c785ce041c10786c68c3324fc494406580ea0d2c304834905ce04dc0758fd700ca02bc40781a7850a02e2057c015171601d41a5936b0c121d7c97592df015d0196032807505ce04dc0758fd7002a2e2c1a592eb25be18243af8619015f0ddc1eb406580ca01d41a582e7026e03ac7eb82a5002a2e2c9b5801d25be0ddc1ba83970156078c0d39135015e19645ff43d7932a15ea032c01500ea0b9c09b83d70696187c2f49139067a03ac15480dd1716186497592df0c120ddc1cc83750c8628cc2f180650c661ad41f585c12251186600a936a87af01d400a81e1872e4daa00ac07505ce186400a82a503423cfc09b401585ce01d41a592df0c321824142930d067a09ec1a48aa50c6e0e840f082c5020e493c1eb8013001e00540748c8907da07bc09b82b300f619442e283ef09821b1e4078ad31da50f5e03a810705ce0d2c96f8609154a078430f85e907ae1b1c09b86b11a4a0ffc262806307e91b1e03a834b0c12186414281e1058a0b9c02a808b02620b1417380550c3201f403a8349020e493c1a58609050a2a9413d86370742078419e82b309ae0fec262864f0ca2171438d81ef004e1e6a30cc1e10d8e02e403b8c15020e01d41a5860905ce0b1436383ad069202e403b80b503c2305404080550eb6172c975833d249e0f5c52184dd16ea3c140a98189055e2de430c8ee096f33cbc78d8ef716ef)) (q (ReplayFast.packedGroup 6 0x15544eb871d197625c409b4079802a04c4948407780f201dc3af8075099a0d2c0ee851709ae37fa0eec75f09ae38920d2c6630cbe38da057c2df09ae1a2c331865f1c0501e63af807506920cf46468c6500f20864638407980ea0d241d0875f00e6335c00a883519a2312c94881df01ba01e203bc75f00ea0d2419e80af191a02bc0d280770ebe01cc03a8349043231c40e0c835102102be03a8723062602bc0e0820d0cd20f9c34e89a110e221ac42e87d310ee07fc3a5875f0e4601cc03a831303ba33dc0838e5c83bb1c8c0ee43e7815e01dc3af8075074201cc19e83e7106a15e47d182651b5d0f9e8f18de0841b1d7c03a833d0696378c3af8723041a1f4c43b83e700ea0d2c3a5875f1cbd0f9e03a834b06261a840ff913724b204e429b8cbb19f108360e080af0ebe01d43918073069621645ea8e5a83bb0b7c34541c18ebe01d4266834b1c6e1d7c2668075067a3754057875f099a01cc71a80750e460c4c16f865f03822682057c1a50ebe13340578d32834b01dc03a83a1002a070c2bc8926815f01d419e834b062602ba083d13724b204e429b8cba815f1d2c3af87230aee34540578139027632ec67240af9a9244dc35087db10ea46bc6a340778e961d7c03a8723099a0d2419e834b062601dc2bc8c651b06427409c8d5f1b4a369c05791e1226d02be3348c4080ef15e403a82a501ba03a41d082e700ee30dc098820d112e22640ee407780ea0a941d0813101723a4c5be407389b201d41a5834900e603ac26d83d500ea0d2c00a868320a201cc07580dd054a131c1e483490a5e03a426d833d05ce01dc1bb83ed26d6024c90e80af00ba027c89c81a5172232ec99a865b0a0215740b687131f7e12247e3407780ee01d41a580150d06414403980eb01ba0a9426383c902620d2429780e909b60b9c1f3840b0826103c2af8fc3020e285c5c5816d03ba0a2a1f3c34b0d0641443d581e987a20eba0f2cb951ded01de03b807506960054341905100e603ac06e82a5098e0f241a4852f01d2136c173837503ca104c4cc8abb15223f0c3d583d112ba34fc3a2871c820f02c405c921d020d07961ba81e903c90f261db83bd081a1eac2d941078d0641441a583a1072e09e413f879126d6017405581ef08164afc0d291d880ef01d41a480150d06136c03b40af87da01741bb84c705660f2465d816d089e157420e83e680ef4144652407385ce01d400a8e8109b6134c26c84c7026e01cc0388ba302da1a0c828906506920d2c297833d0626041c2b6872300ee32c46608cdb19b2323465c8697200a14f40574077a13a01dc770416d86f21d141d6410780ea00541738e812522136c26984d9098e04dc039807117460d241a5852f0d06414419e80b5183648742cf92bf261e15b41cc874526d61574083809d02a6427461a8d06820f41842e2807b8bc6315203bc1c7076e0f4488591150ada104406487450d6a16a2039c1c72522239c04740658d5a40aa00ac07b09a601ec075810700ea0b9c00a8397026e166c9b5401580f603ac1738137002a01d41a4807b020e01dc075868502da0cf41a582e70b362e2c25d84cd09a21e6c3b7806508ce032c24c8f650816103c2ae815306ee13d40cc406580e606ec01e80652512223428a88cc8b3700f44ca401580ee05b41c381171e0e00542cd81f104e21eec3be8b9f00da0214737459b975a2e9c2ea8b7c802b05b400a82291e61125e3988ba480ef01ec075810702da00541739237097604dc2668077182a125c5c58f071e6208a49b583770ac233a4797449780ea01ec0759237020e0b9c09b8077182a29f43b990d926e6020426684bb06920cf424b83ed243a30ca24bc349067a053c5c585610692311c61a8ee687ab290c442420386ee0de41cc83d6815b103c205837706f2159a03dc0ad01d201d41a4820300f60f54152801506960a1c6508dfd0a2e3862159c9fb021e0fb427a8417083a2db2101c16d002a3f141018075015a0a9403d816d1dee08b46b8420380f602b407483d500ea0a940b68015040631147f142039f8a166c7cd40ad82da3b94159807506920d2c60b82e7026e270c159807b00ea0d241a5820306ee125c43985ef0b9602b2439c07b056601d41a58bf4892f01d41a4833d180201f400983ec840701ec17382b300ea0d244e1834b092e080c1318bf50bde1af443985cb8b9638c428b8cca90e70e64776420385ce01d403d82b3026e21cc1014c49872e3e9a101cedd072e0d2419e8c010406004c0a782af188f41e475b4b7b845233aa521ca430a2e144c7074a439c0614546fd49c3802a3ba2159c0151dd248dc03d801500ea0acc1cc83970ada290a159c2b305ce04dc03b923700f605b403a83490696270c8eb82850b964dac60a8c47015a2dec2f785d51c51311e114822d1fa10ace173813700ee32bc91b807b02da005403a82b32052311c2b68d251ae216240e68286988f0d241a583990aee2e349b58c151ae21654622c5971fb50ace173813700ee48dc03d801500ea31141cc82b3138719e44e1936a856701d41cc83a105ce04dc03b923700f600548eb8d250ebe13749b58c150566194c7f885c30c7d31162b692211485310e94e89a0815f0dac0574c41815246bc34b8d64986f01fc13f8210983702e470480b4982f2ebc5a785171741028e1bb8375014530061cb8203011d) (q (ReplayFast.packedGroup 6 0x9940f2c1d703c31cc40fe41dd802a0b9c0988e80820f187c63340afa6d601540f7407b8d6a296203bc01500f64a4409880af002a01ec94880dd01d2135c0e184cd00ee0c8c0f4407785ce01ec03a8015038601dc0f08aa4815f01d41a58349099a0b9c00a807700f6070c0578791261e4afc94880dd01d2041c191820326d5041e03a834b06921334173801500ee01ec0e180af0f224c3c95f929101ba03a43068203055a4daa057c281124501ee26b810701d2077400a80af0c0213341e880750fb60a9403d81e50d0616c42c185d317dd041e0ee82e700ee08340f384d70f9502be0ee810700ee01d41a4833d05ce07b4057813709ae0aa2057c075054a078c05741ed802a01d40f682a509ae254c1d741ed80ea0b9c03b81dd041a13341a58349067614ec00a8e81026e079c0e384d70aea275c3dd808b00ae2e2c43986330c8107760f2807b020e01dc26680150d0601d41a4833d06960b9c1e4813703da0f5c1738077020e0f2409b909d03ba140c4eb85ac83bb0b9c03a834900ee0f2400a8e81038e04dc083909d06960cf426b868302a605540ee89d7019240a43cd85830cb61ad454086fa83db135c189930f0f22427409c815303ba37447128e27226e1c941f3407b899a01d41a4834b03da0fac3c882e7002a07b41e483eb00ea0d2c98784d7069201dc09b810700e60cf484e815327aa07744eb8835205201ec93643eb85ce01d41a4807703da0f2400a8e81038e04dc08383eb213a135c26685690d06163c19e834b0b5a07744eb850302aa03243cd85830cb61ad420883d11dc2188c69985171a8d188e761803725d916b626b80150d0601d41a4833d02a6141428391530f350fae17381ed0792005409b868307af2cd42d5801509ae01cc2c193d48793135c03a82a501d201dc26680150d060b9c1e483ad06ee0de43cd858307ae16cc260895087af0054173807700ea0d2c34184cd054a0f241d683750f36160c1bc8377058a037407483d700f6393430687ab0b9a0fac21243c980ea0cf41a480dd04c60d2c00a8683099a0a941cb84c10b5a0fb4049936b0792188a2d6c0e9015e13342d683b707a2104c3cd842b0cb116b603a82a5002a1a0c1a583af268e0f5e03a834b261e4afc1a48015099a0a942d68077082610341eb8b8b0c471ac43cd45ad8676254c56783ae83db02bc03b8075067a0b9c10681ed0fb62e0410c8b7e83db0b9c03b820d020e02bc266807506920cf41a5813709ae0aa429d857513ae1eec0f68b80855342742bd8503237205541bb87d7226107b626b820d0432343a0f2c4cd002a1a0c03a87730b0607940f380e9054a16b468b85b083cf00542c1807705ce3a042608137038e135c6a990410b92188c8e741e5802a1dcc2c18107015e01dc266868300ea0d2419e834b05ce0aa41d6936b03ca04dc03e81e7213a15ec64480c92052140c8dc865b03ba1ad4540926c83cf0cec59a8acf20fd07960f681e7002a160c039868300ea0d241a580e901ba0a94212876f0d62104c3dc8b391596183428b81e48edf0edc206860d0b650aa600a87730b061dbc083807506ee0de41cb888510f2130426680150d0601d41a4833d06960b9c7408137037e071c03882a911ce42740a980c926f9239e29d893e8553053c21282a9213922161bc82c509ae00543b985830ede133434182e7110a04dc8988a70910b160c34180dd14e11dce26b876f015e01cc03a833d110a4f543ed8772910b01cc9ea876f0f9521ce1cb8285011d1f6e14288788faf0a141d647cb820e01dc266801500ea0d2419e834b05ce3a0409b81bf038e1f2c84e857b0a0646e40aa8377003607bc9b547cb867614ec2ba89d70f76023c1bc83970c66190a3ddc285127d1e6e03993d48f230cec5674773977608645ec476f85ce01dc244820d00e6307a083c07300ea0d241738077020e070610681c0820f01d41a4810709ae31b2350c34b069231d40ea8b8b18ee1c94624936a820f02bc03b807300ea0d2419e834b05ce041a2e5cc610cbe32d2083c10709ae2d62083c4d70b960eb41bc86a104ca041a350cfa7147e32a22e5c4d7050a3292083c219187d02be03b84cd00e601d41a4833d06960b9c0838b4f015e0a1463240af8912314c61d8c5718d2319c1d6837918d61c947d3912110b202ba244c37504f20eb2106c37504f60eb2083c0750696041c26b8d78820f01cc2e581071b4608342608d8e841b01cc03a82e700ee0cf46b0869d09120c4c3508377041a0eb2350cdab19de07fc3eb881b08f112264ce820d850a2eb2083c5cb00ea0cf417381071abe33f41068d65133a0a145cd420d80ea13341a583130e4a1a5c24441078b9619a428b8075067a0c4c173869d0d42342c3b78d0d0e4a08348d7886b0fa621dc083476f933a0a145be46a18d3a19a428b807506260b7c350836903fe1f5c3ed887501521c943b78b8b098207543e6810109ae35ba3b7c4d71af51a8603b84cd00ea0d2c18982e70ee61a843b7477380ee01d4173837903ba0eb4676828516dd1dbe6d38cf106ee0eb41428bb08d431a743928489891246ba2e5c077099a01cc03a833d1a0636146ad82df0d3a172c6c487251dd90f9e1f387d68b97133403a833d1ab601dc18982e7171613040ee81d51afa339c1b481ff02021f2a244c87107cf2174057420d99fa2ffc67141dd86f2) (ReplayFast.packedGroup 6 0xdc423c92a3103a21fa08ec2d90f1a1f84803811c835f19e417441a5828a2732089c11323f5040e0818014829f03fc091414d868e457209bc669053a1f143ba881510ea11dc32586c8821f40bc482860c820f089c11040e981e203d4152817081bb10e421b8eb081af1c3405dc577142502be26784c90ed502a60ab816e81430fdc779409f9a322a2439487330e6a392203bcbb717761cac5df40758e663eca039c5cf119101765e5831517b5015e2ad838502221c7432b84b280ab01248fc401580aa01cc05c8075072e0154039827f06960d2400a868300ee0b9c09b80eb054a015c04f8181014209e41428b8d26d6078c98792bf016201740558cbb266a43b4870860d081a44e42c285b081434dac02a82e7026e037400a868300ea0d2419e810f1722322420e858524e9027e1d08eec80af015c77240798aae2b1a039c05700aa01dc039807506920cf41a582e7026e03a407580dd00f20e841cb880f05664dac4958ed30c323cd2047cc0d181e1c94608407980ea0d2402a82e7026e0a9407580cd00ae01dc039833d0696203c4938ba1169e2ebc5cd8bad00f2198c054887117a213145cf4079975e125c5d6405780aa01dc03a834906960b9c4d9852e80ab01dc039801500ea0d2419e834b00ae0e840ee82a500aa023c03c841308461b9c0d790651115023e0e182a50e461a0c1898029081a1074373820302aa42740f4892d12822514490891118c22f542888c4280f301d4189834b067a0d2400a807300ee015c1cc81dd054a01540df81c7005a070c0d4872300ce1a0c9b581d5013e134404083fd098a0fec050880f015e023c09c80d701762e4c5c28b871702197c22e869d134201e486440d782721c8c057880f184a2f645fe8c050d3a19a422e90c9235e01e62be8079131902ee40787230d06174c05d8c21183a49b431a907e81770b7c32f81fd0d16216c4238b79015209945eb8835176502be4078106814301d41a4834b00ee0b9c0ee82a5002a06fc0e38055005a027c1fd84c50102015c1cc936b00e6070c34180a724da02bc05d80a101ae1254065808f08da15743a4881081af134429783fd010232ec064814d01ad041e5ad8b4d16d233145b38b5513424a745ea40d79dc238248768427042e4cbc5c740bb80ea0d2c19e8349002a01cc03b805707320774152809f07f602049b580a724da071c0e183e3082e054c0478b4d16c62d9a04fc07500ae0e649b581d505ce0d2c19e8349002a01cc03b83a103ba0a9402a81c7037e070c341808b1252032404f86550b3e041c05a809d224a46e431f8d72813f24a4064808b074202d432d850702a60e84033809d013e02ec4ce86b50bf22a0431f40bb83521d843558a69079a1c8c7118d29034a36c46ba826503f9028e7d2856b1f4501e6064865b0a0e1c2c0cc815280ab0b9c03a805707320152038c3b7077a16c202bc0a300e201f403a8397067a077417384890102015c1528015038e06fc03c80770d060d241a580bb08e214bc84e81c1191203240a780af020e05342c186b5082243b41e885aa8177028c0388285010201d40ee801500ee0d241a5811701763ba477690d51dca15c461783d48177028c038807d050a01d41cb833d03ba020402b82a5002a01e403b80730b1e0d241a581170526177c75b8eed017600dc7708b291dca15c456940bb9d3e10e40f380d7017602f46448eca83cf1e243c388430fde20242f883c708b214543988ee11dca121471a41e19bae08646db41c1837e02bc84e8c890192053c08381990e2640a4936414f8192054c28381078d06454c0574071814601c4173848900ae01d40ee82a500ee00543418349067a0d2c1d6837706f2041c0f3846703c2032a083c1c7037e053c0f28b75213a104c29840a380ae01d40ee82a500f201dc039801506920cf41a5831301460b141bb837906ea0e5c083801b029e427429790d5097642742858561142e1f7479b82291e11041e0e3808b09a213141fd90b10a5e158484e8153082e1084319880f0c862b7a051c2e7014601d41a481dd00ae0a9400a81c700f201dc19e834b011e322489884d10a5e203c772408fa13a14bc268808e80af0b9c03a81dd002a071c03c807706920cf408384bb09a20704051808b22620fb402b8b8b0ac230d41568397011d0ab61d683751f4a0aa65a88ca3169d0706173807503ba0a9408384d1097600540e381bf00f201dc34183490696122403881c116ea080c88a890f122e244c57482651db9080e1dd83b7081a14c424c41e9926624c488a41c1867a12240e381bf054a1a0c1a4834b08ce032c0f083ad00fa07040a98199205202bc2c1865b03d21c4c37d41ed9982321466b41e9883215720e0c46709fa07020f0c3772636054c0e0c4990a0e16a2083c2e700ea07740d4807900ee01cc00a8349067a0704244808109ba041c1bb8397123e07820f2c1c7037e1a0c0f241e780ee01cc04084dd002a41940f041e5a22a10945ba807a83c301c405a893f11c6420420a84b308d64452083c48900ce0d241d6936b04c60a140ea8c9f06920cf4083834906960cf42e581e1190a07f40f28c3a83830b9c03a807900e60d240e0807503ba06a403c806700ee01cc1a4834b03cd028e03e80a3075907861a4834b18ea30f435081e083cb086464881e5187d079e5a88b4d16d233145b38b5f169e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24148c48721218a1b94371937f0f8605cc3e4881080cb01945f684268723181431486a3038a167c2fe867b0bfe0e4493046298d46167c2fe86050cf618a438b870d0fb518a62fe8605038a167c33d85ff0c524f5439dc73b21260afc12e4629802e00445158065084d0e4635186290722241439087c327a918a602080170022203c41586e50dc61cec9ea8629084e1414416c1730f923292415c6a30fb60b1415f85c921264f52407c011001e11241f7846921e51f363e68eb68fb7465c00b80110e3601948c947d59a92258439784d51a711f362ff81fb038a17f456781c71a26169c33d858f1dc207ec7728d29209611cc3f88d330eda12642ec84d10992195c6158d390dea033c39b8c4b069a346a297c6a70a5d1e163c2842b07a51f0e162870f0b8d0bc617887da857714f443b906325460aec8f747778a52427a3bac0d310591be6175828113391b2e3928697235d194617080cf0cca21522eecedf1d6e058477245818d521be22b0c319065636ea26fc6750b5512e61148edc88eb28343998a0888771f54013812e8717197c863868b057642f2159c2ed06ea0acc16581090acd0d8e32f87310d150ce61ba8884824f049c3ad8e2685eb0b4c067866b0672426a093c12707310b463a88398852f1b2c8f2829a842f0df40a28310826f03fc55b41278cf2370c33b8e050ce638b4346868f042e04dc6f2812706260c846e98373075104de33c8dc3042e30c416986771c0a034c34686751c3619cc716838b065a469c3df87c50eea418c40a843b097e38442888735026d085e34686791b8619dc70286731c5a13642638e111c0e0b4467988f5103e428410b8de5059e0d8c19682f5071d085e33b8e050cf2370c1688cf30ce638b434684d91c2214442638e070cba21e488480d5195623d440c90a30a7e158433a8e1b0ca236d426f8297042e3eb2168c68d0d1e19d470d86791b8619dc70286731c5a11d425c8de506ee0eb426f82d110dd137e3bb8d7a897319dc7028475020a19cc71686791b8619d470d82cf065a0ab44b681b1019a34bc91b8bf688eb04142638e0708ba19cc71684d91c22144434786751c3619e46e1865d0f8a1dd440a8875117a11d465584df097236d440787db1c42174469744df8d1a19e46e186731c5a0ddc1be8de51ba60bd452a44b98d1a19d470d86791b8619cc71684b91bca0cb417a85950d9512e69138217867e21c46bd41278cf2370c33a8e1b1c5a19a461880d305a60a743df87c50eea418c83e881510ea12e421d84bf1c22144409382170b2a1b3221dcc310cd211c45598e0709be117407f9003093e48a42b48581087613a4415854a897319e46938dc2871715b46e182d310f20d8c4708e050cee132c25c87c71c22381c697853f071638b41968735233641ec3f181f30f990e2e16985dd1af606ac135838b0fc61f0c40d929705351776189832b062a32ac6e985290bb923862b68dc305a619c455b878d214621841948d7a90f303f40808c31098e381a328c37505de0e64328867510f234bc442c273075921e670d85d11c4e46f471042f585ea13648498e110e6a38b2439c0ff044105360a2837d029921c610c8dd290df34bc13f8bf690ab4cc414e4851a1fa0fd217fc13b05fd20d688680aa905b0b4c95b482581aa034447048218c9e0e62407c1eb0595203631681eb0c6120263868639212e130c3b447e188560f42248c5890b920ef4016447b8dc610b431d84910c1a4c3c2d290ed08f645d23c4c0390bbe08b446e478796f6215477d45f78f121e1a0afc4ef02be08d42fb851c8c3320b430c47dd885a29645858f8e8fb7077c15947cb9c82390c3998de68f770fec2e0926e8f73392472587331bd91eae16182bf03311e6e398851114a91e562fe8605084d1e4615f82c3028a06523c4c7891ad61c946b447898e5a1ca46d447879b5a35b43998daa8f0b45446c8477387b216f49368e568edf1414930471d883e103430646fb8c961832379c03525691b9e0f8826b136e27744ec90430ba62752358c64b0bd11aae26c808c8c9b1b4436e8a588c971b643758a5881b300d48af40bd817a13bc23990cd0fd21fbc805878720660362324c60d0c161adc2c7882486d316648b142ff86d20bfc0bf879f0fb1191e32588590d16191c3248ab10e05192e43b90630e06192c24f461d86c2431a1f9c6ff1682187420385b70a8e126c1f945818cce1a642c0864c8d4345c486e865a88071fbc3f69033100e100c28c466390461fec8c1851c8cb315ac40646558a060542320c5711f55187e2b584e9162d1866404922e8bf305dc2e5d14f0f0a217a2d6c69d03fd161604e8f6a8afb07ec9354557a01e1e54825453b90de2082297c46924c114962928cdf0e5e330a292c72d0e6e331a26ecfb50329125e01a8e8523bd119e03185c307e108ee21c823b08ad109651d90228833177c1178ac287cf47a41f343ed83f22c1a1f5c5e30c6e2b3a1f3d3bb07890f8e36c865a87af113431a8a6287ab0d8c80a82ac8427144439382128793145419c80d5026d0f1e1c186a3232e097437a8ecd0de50b76331847905ba1a2a1ccc2ef0d250d1e1bc8ac68677145453291a28647198c22e885085d30e0484742b387023c02156c66b065a0a6a110cc83212a2ada10bc6470c9611da0f4c5250af5079e07f812483bb0d2496841c18a8a) (ReplayFast.packedGroup 6 0xee44158a7e934317444d449998d4629624caca870b9e29ea156c2cf0559263620f841512db1be4175820d0c6525862e98aaa92bb0864530495b8a2224ca4a8c3b70772020c1ff493f95562abc3928ab488eb11d44f549319262277247cc8f9136124c659d8331150d20b641688948c230ef41db802b002e1844495c6750b61248e1ff891f89b6021a48bca9f0b9e2aaa489c219141124465978b1f0ba626a2473c8e7164d243e4ee89d50ba625fa47cc98f0e6626b2473cb230e6629fa470cb2711bf2cec2e989b0917b2aac442c5d3154521e65358aab0e662aba43acb37165e1cb454148718ae23eda437cb33165e1ccc541486995fa2ccc3988b2e86730bac19c485580a221a2416c5d3119120ae47e898e902319fc0e7480f8ba22a8a3f7c7ef13820c7450c47ef862e0c544dd47e9806a4af41e285d11df11f6e4758a2112b629bc14c907a8df7107c20686fa8fab0edc98840bd82b600dc05e47cd889e024c28090d28f8704a4859477381fe0b8447c868a8edf0b0c46f472194b60c541968c908dc710a424292128d4f025427e8b208c9300a487c45fda50e1842297c0352589148602c84a387f64402218c71522c901de064926080cb0b041589264805f128c21886e500ca01dc020803d038a167c2ff802f09aa1d5c2ee8175017202c42908810805f128c032803d002e00442d385fd0c0a00bc213852f0161128e2ff807708621b940208628805f163c2ff85fd0b4e01dc21886d10dca071c0208017005e00440098605082e139c25192610d4e1b8c0b98d1f0e420f143f487ef201640cc3248ec31da62a3417d8f128c93192487484730ad63b12390cf1d1e363c3c2b58c7f18bd18a62ee817516c914861448251237510c629085a708623c8c25186b70bfe18142d38041038e01dc31446a78d4e1dba314cebf1e3a3c6c21a84e90ade48bc6e28afb100a208c33180d50a3110c62518077008200bc35b858f078a1fb4403843108b63cbc2abc43525e910c679d8ec908623cd22a9c56f1f85148603b857b0947019401e800f0b4e14841ff8447268501962a986d90bfe071403285570026498429093d50996128a2a9c5ff008201dc03285570c52005c00880130b3e181433d86f50d4a1aa42a9937f105918a637286288dc705643e4850521f118a60ba85dd1949155e03280770af617fc0e28065007a2fc43ab874f27aa155c14480b88aaf167c8dd81eb0c5242c2218c47309d215ac9254065807a169c3718065086200bc2c785571cd60f143f68807245e39c22abc6e30c52019421881c7008200bc2d386050bfe155c78e8ebf1e3213a42b58435245e0ed46a28dc1100a033c3314557805e163c1e287ed100e48bc42f80650c523c9a032c0650bfa17fc29085568dc710c4017800f0b4e17fc2c786e30e423c841e287ed100e48bc79c924310be3caa390d18f2556382c2b58f1d24863c62371c03d005e169c2c78e73255639aa218c077005e003c2d385ff0b1e10c437192431fd61c82371c58f24da1b8c7f392ab1fc11b8e70e85bd1e6510c603b8065007a00bc2cf85a70bfa17fc2c784310b6e148431485c9101a11447db83c50fd21fd4371924d1e4910c631684310e434ad478d46e39cfa3a5c8268e988c5300442fe8605101e3a0c35392608aaf11343164523801e004c252846f082e0fba290c0170022167c2fe86051456109c352840189fe49821c8c50124c1086e48d84a280ef086c03b803d0bfe02c45f8421b802e00442fe86050436109c2cf867b1615086e36b859f12361144225926d0bfe01dc22784170dae1b8c0e2801327aa498423784bf1c16086c79693391e81086e2b78f2726723ce203bc03d002e00442cf85a70bfa181433d80770a5e086a03bc03d01621b5c0098391082e100430285fd0b4e004401e8391082e1c842cf80772376004c2ff85210dae1b8c03281c524c2246c251846f094a3bac2918f2d1e4e1bfc9658d490ba63972291c5bd1dda39643b9872b1c7d0e4633d86050bfa004400b859f04372c2c21340778dde086c2ff81c505163e7c37181c70026105c03b852721f20eac68f831e80ef18142fe85a7002200f420b872104361b8c2ff81c505163e9c009852100ca3a8c786824500ed086e00985ff0c0a17f42d38011002e00f429086e30dde01940e28263043613f4213852f016643e429383ab0722148a297c44b07fd148e39d8e748437098c00985210dc61bbc68f821a8a431b5c2cf867b099e498458584c308dd086e1d586ef0bfe00f40e386d70dc601940e2801304363ecc1c885210803148c25e846f24c10e461c8840104d637bc6f3872b1be510066d18d670e6e36521c8c7d51a31086e113821b1cea357c0fd8cfb062a33fa10dc3891acd01961c886a3038e010401e81c5002e00bc008800f0b3e169c2fe86050cf617fc2c7926100ca18a4390841709ce14bc282846504362b1c1a38b0b13ee0e141c182550dea0d440ac81c50bfe0a2420085568e7707ec5c74557808200f42d38f231cd61f347814401808200f400b802f002217f430285ff0b1e10041e287e90fde1e0481990e908e6398c74d8ec51f223ad2200c041007a3cd473787cd1e0d086e35b86e50dc61cfc0b98fff063e3eb47d487c907663c4c7678ebd080219242ab9073210611cc10d853f1af91c8674183fe8c531a8c02080130e76)) (q (ReplayFast.packedGroup 6 0x3bb43928a6103fe1dbc51c832106d619ac34b83bb0772277417f8a0906ea082c1068b2305820b3417582ed053609644d689030f7e184c0ec88770e0e27d429b80ff09662b9a17fceed0e4a25744ee429b859a0bac14d81ab135904ee09080571dda083c3928a870dfa2a9451d802b002e058c530813b069246b41d5807b05021a0c4ee85e9039a314209dc2e302c63bb43928a61128207fc1d6876f06ee00544b9890301fa04ea0ffc2851191058e1718373067a0ea209dc697064e07fc09d82ff0fb215143cc8ae702c6145c25a8acc80f7107c20e837300f5083e02b8a8b1dda048437e8aa506c20d54107436186c22c9c09088de841f015c5458eed02421bf4552841f083a0eec1758281041e19141d683ab06e6270a1b0c12100ae2a2c77686fd154a0ef41dc85c906ab233416282c10fad08862ea8b188243048411084db09aa133c48384c3160a15b45688aeb147a14f407f80d305a6400c9e2881e84432abc090c5331dda1c9c0908af30a662ac2090c6971dda1c9c52a86670442136c26a84cf11e6130c2b68abd15b2048451442219dda1c9c1108a9b09962a4a110c6971dda1c9c54d8a550cce13642b684bf11d2287454b812188ba03562cc859123e2320a02bceed070e015c37e872916020484509405781aa3bb41c3887900ae035459d8eed070e21bc5a189b311ce174c47c89511199035629980571dda0354570812189aa2aba06ac057168626cc593856d147a0b3c55784cf15a203543e384c309b6193c575890715ae03fc5068ab706c2076c80940d5963217444d840579dda1cd406a812100ae08845158ae1227e193c3e383d48443015c06a8121099614cc1bf84d504162ad425f913f0c9e1a5435784d90f8e264c5498a9f11d22a5c5248aa305ae076433480ff08ba0d7c90f405781aa0484110805706aa13cc26a8ab489e73d5c26a8533154e264c54f8621101d0d5626a8ab505ea193c3e340579dda1cd41de83b9145627e402b836115b20d542b687c711fa28a433b8af7059e2af40ed8a9b09b623cc07f924686ab3bb457083d51455088606a81211dda1cd41108a2b15c227e44b1835507ab0f542998af287ab267c4d985d115ed0d561b08eed0e6a0ef41dc856d0f8e23f4514867715ee0b3c55e81db1536136c27988f28443035409083bd077213541aa8533099608842b688fd09b216b44f789591546287447481db059e06cc07e83d48b5b2b044fe8967161a28b447b836103b60b3c279d1a701fa4052110c0d509e60d54090853309aa13642b684cb04422ad44c989b3101d0886560896711ee268c51680fd03560882299d2870c2113ce090837f89aa2a9a1aac0d51566048209bc3bd077226da090ceed0e660e1c00f8415128221bc4eb8a13026e25cc0908a610d5e27dc1bf913f0a9e1c6c23a80ab15ce188408088e703b627741c38a1310de1ccc441834314720b3c1ea88c90356262447c41219dda1ccc776835502423bb41c3886f119209f43214121870e04821aaca13070e21bc3138120826f3bb450989d7070e21bc39989eb13b2189c530812188ea08644ee40d581aa056400b8029026e04842b692ba824304dc06683331dda1ccc1c383bd077621bc4eb8a131366239c24784cd096a41dc4818ae714c20b6407f835f02421e2c3e989f50b5a076c4b984750c4e27aa17ac3851f1104de0ac8eed070e005c01480f701e215b458b89d681ab056477687350e660e1c20e840d07620ee406a813710de275c5098adf05ea14cc56685170cd226cc7c188e70b7221e425e843309e62b9c42286990ff90bd677689d70e66288458384b514721334573890301fe0bd209bc0d50ada0564546835509aa04da1aac56d02b22ba454683331dda1cd41c38bf91f020d5452a8eed077a0eec51590770cea2bcc2ca86b11f0d04de1998eed0e6a2a6c50e8a9309b20b3c95b84bf11d21f1454b907d026d035606a856d1dda1ccc1c389d714422c1c56680d113aa2c5e26b8878960f0edc1dd8685093128860ac8eed13ae0e1c20e840d0a66132443c40d582b23bb439a8a21151a209426c8a2901aa2af2510c733070e275c51c80cf01aa27542668acc904b209451080cf11d52a362658a8c960328ac5478a8b0e4e29da55dcabb15052bee339899895d310742068531099614ca570cb330e6a2bf2561cac315c12b7e20e802902aa27640a84a1394261ccc3968b4295a70ef41db929489bf0ef41db84de95972bf439b8b2e95872b0c584872d16012b0e39b872f167d2aee59b872f15f92ace26a89c49563135454f43e1877a0f82552cb2f166e1c945994a918e562cba546c41d0cee080a408c02b002e19ec4084a89869640d2538c41f082a29961ba93a894c704ec7654a5b93ba25fc2ea89d093b315544fb41b983723eea4d9c3bd077226ca4c5c82d1181260e4bf898b0432260a2f7c9d9162217bc5994a55876e3b82521cc39162128fe1de83b905820bac2e48910947728ec51f8b090e4a2c1251fc72b0e622d0a51dcb3b167e1c9c580420b877a0ee43128ff6835b082c0d581ad145928ae5158b430e5e2c12515c7350e522c224ebc9d716761cdc5824a1789922b22509cb3f0e522cea12ec38504b927ae77689d70e661ca47ab8b3e93af1ccc39a8b0093ab240c39988e493871ad493086b0936f2a8c47e8992936718842e2482b877a) (ReplayFast.packedGroup 6 0x2141e645e9946a2cbc56482d5254a24047ac45bb877a0eec414451791ca28645438a730a2e29ba2d6c9c1065a26ea2c8cb2f163e173c588458591fa18ba042c8c5010a233229fc2c32471145e069877289e70b54908923a89970eec1dc8111096512d6170868a88eb0b8416c8a8688cf19ac32f8a3885fb033c3918a7714de144415d88310ae50216458846705fa1bf4067841d081a00ac00b801f082a00a404287652512133c261852b116a22dc2ae85110a7a3f0a042c2fd08ce22ac1b288b1010a22241db83b907fe019c06787230842107c2068759097a132446488b7116a197c130877310b203340698877114646a494886130c1e18fa233c8b1019e1d7c3ad82eb05fa1a5c39183bd077223f41db802b002e007c01483ff010a019c46088c925122224170836310b2218c43b907d02960d54448889d0d9e079c45b43558c2a46d217ec0cf08ce0bf2042c3b7077202141ff42fd86aa2344067874105fa2324455889d0c3a0cc444c43558842105400f904503be0d5446844678e92234202bc057019e2a2a090c0cf02422d0a21fc64f0e35108621088cd019e2314143c3b70c761f5410383af050e22fa210c42111920f363ea8017003e0f32210c8cd019e23141eac689077a0ee431c85c513150f3648f808a870714fc577437f86be0c6c1c6436b9dca1b0c76f4367877a0edc4954361884227fa1aac383222d01ee1bc807a864f02fc3e142bb8e4e0aea191c22726c90c8613e858485ff0b4c43042f580b2235a168c2e125710a6e198897882971c9c0a5427b88921eea0b6c2ef02d909d62ba896884bf09d412f42598ce60b42107c44908cd07fe1bc935a819f1adc067418f831e4caa07cc43f01f1076e20790c283af0b0c9c741ab87fa42da0b1c681079903560678057151604845a180d51665049e06788cc81ab0de41db802b003e0ee4142827b050218840f780d507fe2aba06ac017003e3aea067c1db1dda049c067886902c60a1406a41638056005c0ed8eed024e033c4348a3b0df2267417181c905820de488b81ab0c42058c4d689dd141228e413289de83573bb409380cf147621a40ed8379133a0b0488b86f9077a0ee48a285cd05fe058e398899f0ba62bda06ac02b002e007c01488c90e624a22067c1ff09ae03540ed81210056005c01481ab12160a6c1d589e503ae0dcc0b1833f075a29044a480ef05d6033c85a89b483af04840ed81ab01aa0a6c52a8a6703ae0dd410682f50582143c12b41d793ca086450841ab83b6035409381ff03ae083c1d5825903560bfe530891313b906ae0ed812703fe03540eb83ab0056083c12c899d05c6005c37c81c9099226cc4c1890f0356174c50041ab802e00a407a81ab0ba628c20d5c2650356174c7b988fb01a62b1217ac12103b60eb417589b50582049c59f841f081a0ee430790b10ba62caa14dc28511a1075e37c83b7002e007c1dc82851eed03560ff81db0242007c59b8379097a0a6c57182f504c6035451a8163235a297449e8adf09ae23fc17080ff14c625bc7ab85550c263a5404b91c104a209fc50289a903ae0d9a06ac1ff01aa135c47f40d5853607fc7768121166e12f45718a5503b60de419083a90df60c4c32f83bd076e03fc17f87bf0f8a418c40a84c915921174069900308ee14dc35c905701aa193c2d58b108643049c51f81da85ff1dd450b42f583b604840938b3706f228fc1d6429b824e2cba12cc3790d5e0c4419f8ade83ff2a9c09381db1dda07fc37c893e83ff049c0ff8993136622f2107c99d05820de488b41ff824e24fc776412783fe135409341ad835a268c4c381b312fd049e0ed8121024e076c0ff82ef02da083c12c88b103b60bbc0ff801f082a122405880ab10420bd212cc017003e1aaa107c27f116107fe0ff8aa709b6133c0ff820f0ada28d2107c1db05de04840ff8b3706f20ea41898afd0cd62b2447f85110eea034c3e28815098648a457141ff83b6048420e840d002e00a40ff8293041e2c2409384db099e242c2958ad501ea034c2888f6c841f0bbc4ce86f9050a22c414283b7002e007c1dc892283ff076c177853302420a6c10781ff0242096214dc6f904b315b4520420f8ada261a0ffc1f103b600ac00b899d050a17a40e681e31131076e02b81db041e09640ff41db80ae2a1c7768121151e096450c866b05aa1cc453b81db13ee29141908879097a15ec539850b09ae13244728a6f01a6218491488150f89076e02b8eed150e1cc453b825914320b543358121151e14dc2a7855514e6255408081db148a1a74190829b11ca21e4191900305fd0c8e02b8a8705aa2064851886105ff132453741db8202015c5438eed10de048454783bd07761abc83b9145227e188423a88e706da076c15e881d0b9e400c53d868114dd0a6e02b8121151e3bb4543873114ee153c539855512aa040429b825914320b5443784cd14de400c40c881f06461f444d985bb11cd09662b680571dda21bc0908a8f04b21a0c4d9899511cd096652c886f150e26cc4738995076e4b6c0e185d311f1083e26d8a6a83ff28642998a7b14aa23940ff8a6f14d6130c539859910e507fe2678a6a82770dcc171833d074d048602b8eed0dfa0484552820f0e4a2a1c09d8eed0e4a07fc12c8373147200ac00b802907560eb419f82eb05da27744a089ad0392240c0778e8684b3))) (q (q (ReplayFast.packedGroup 6 0x19842d58a9e84172a6c55a872f1dda10741de83bb082a082c54984bb0aba2a5c29e8a0f1f59082e16d872f1eb2219485091a0829b2a6c55a80eb15560b6c397841d077610541dc814b034e2a4c7ac885920c6082c7098a1d062a29240a6856312b23fc423c8a96841700ac00b801f00520c9419789c4834f0c4c0158017003e00a421087df064a0cac50e414b877a00ac00b83bb003e00a4272867d0cb61aa4524831506322874140832481d71cbc776874d155e0f243978eed0e9a2abc0758881214221ec4238697200a2a4c8d182d909a623a2075d299029614dc29e895909962a5a00ac12d002a03ac0d383790e7e407c4cc867d0ce613920d3c015025a2a6c55a8aa70eaa3bb43958259155504de03986e5183503ae00a807304f227bc4e283410432292200acaaf019e00543a48aa6802b2abc067812d002a264c09b80eb154504de09b8aaf019e069c55a8a9b152e14f45578697019e1c8c555876105be082c1b189ef10b20dbc9d04137955e2ad434b80cf0e462a6c09b8aa3034e2aac3b082df04160d8c4f7885906de21dc382814b0a6e132c4ac41a78eb604d209bcaaf019e03ae4b0875b154d00565578ab50d2e033c391812d153607c41758aa70eb604dc555865f01d6005442c887706aa052c4f786cf12b1005691d84b5143a23a4084801481d72aac32f80cf0e462a5c29e81a710fa217440d8363247612d415c8917143a23a48f7929101d62a4a0d3c697019e1c8c0398355034e48f44f789590c26097a096c12d154d069e1b88545254504b63448993034e2aac16f812d0e461d7c3a9874714d62abc55a83650cbe1a2c43290a1224e2a7c355838c825b1a244c981a71556033c557812d09b11ae6555899309b3175454f41a7932601cc1de80170776007c3ac84d9019e023455786730cb61aa452481a714d61ae413e89ef0432271235cc0cf155e0ef41dd86730cb61aa452486450c96271413583171f3d069e0d380728d131a2455587591092033c557468983e204dc34486b9019e2abc09689168d7307c409b80730e461d7c3a9874714d62abc55a82db0cbe1a5c1b2868b10b2219443b90a125321c0c1aa861313de097c4ac8545152e130447483c923351aae0968aaf019e1d7c535826913de082c442438d871a0f2619889c4825b01cc3a9867b0bfe3bb44cc8ab50e5a29ac042c285183501ce458812d09aa135c0428073079219ec45f43c98d7223141e48eed010a0ef41db86ab0e5a306458a46ab810a26643558b1c80e70ef41db8017003e0ee41ff808711fa01cc46046df950e265453d85d510551aae46280850c2b0ef463743c9825a02143a988c4836719fc32d412d825a22ac0158017003e00a494481b3010a1aac39b83c8836706cc77645cf865226f20d9c0850366161636983d58dbe2962143cacd158a173c56041b3810a06cc14386730b0a3bb43a688c4850f00ac0148017003e4a2409688ab04c6021446487371dda1854451867f13321da414383d48c2b04b445588c905b61cdc042923b10ca42847fc88131122229c0a6888d06560ada0dccd2d076e06e48888b1d161a27f430a8f3d0f123bf21afc36506be299a37cc9dd13ca27244a789cb0dc30b6c16e469d8f0e296a2d9c3bd076e17fc2d9428181da0a0214ecacb150506ce0d9829d0b0b1aac45d429d9dda0a7404288c50e9a232214ec1b3010a0a7477686b103660a74776808511323b7476f864d04663ba214ec6890d3906ce04286730366232445d8eed025a1cdc45541b38b0a06cc042867f114506ce04286e102ea19cc46480cd010a1c8c33d865d025a48ec27982d510b6428c14e81b313a20ca453d41b38366226205ec0bd1f851b2e1de83bb141e131432d46b9825a22aa34ec12d010a266456145858b0a00ac0148017003e4a2434e86ab1dda0214358c3bd0776283a355c12d11560214397899911a11a7609688ab010a1b843398eed0e6e23222c2c085083a00a487c8584832f17740cb461194e614f45474585926a2232294c01700522c92262c41d00521aa436981551269119e5488afc8843039c33e8280879b19f44cc4281876e0eec294849883ff0ef41dd8911148604d433d908a826b0ef41dc86110b8904b60968085026a07fc14088c4879319cc4644281810a1a8c0f883bd0776188432d88c10ce620b209ac8d1118a02141de83b7026a19ec60c4135826a0a0445d83c9119204b42ea88be8793135445842819dda02143958259119104d60428755118904b644a812d118a021414087550c8504b644a8085077a0ee409688fd0eaa2632096c8950c2229c409682eb010a1cfc1d6412d883e0ef420a83b9050209cc2c241278cc213ca042c085112a231404287d5002e007c043808b09ae136c093812d0eca26cc4c5412d810a005c00f87d5010e022c262812d026a136c26b88cd024e1c8c46284210e920054233869d079a107420a855d05be1a2c42c885b0fa6211c35583c9144a0aec52046ab883a10542ae8ad9161207044b1837727b20e9409c8313226e1b2c529814512650f261e4879b0d56293c4978373067e2942355d06311ea0aec4bd8a67129205149ec469d810a005c00f87d5010e022c26888b48cef2c542e98b0c8ceb14dc2a0853d12ee132c57546658cca13ca1e6c3cd1191184620f8017004a007c20a802907722034248862c879b) (ReplayFast.packedGroup 6 0x5426a801501d6048c0d881dd0052135c00b84c901e224e420e88751dda07fc0d986a90da605543e4893c83ff048c01481b1002a135c00b84c901e224e407581dd10ea1ac477641dd8052135c00b84c901e224e433f841d077a00ac1dd875309aa185477682b903b2073415a834502aa1b6c84e41d992a201ca0d8c1b10ea61d3c00a83b707720ffc00a8073010607fa0d8c1230cfe149c039834f002a135c075841d076e00ac00b8025003e105401483b91dda42ac2bd86f70d52135425e856703ba21d42ff83ff12a2019c0e681b1056a4abc06682c1059a124436f835f03b2240c5738b23029e03fc1b841d98e5a175458e41b1936a26b4396898e824700541db83b907fe0054039808300ce0cac29384d701d6005c01484d5099212f407a8123069a05d2091c123143229040ec8a3882470bdc014801701ea0a7c42c885b10c6428c83e81230362034c485890311ca07663968eed0ea607fa0d8cad511d629bc4cb8ab90a2a0d9423a80ff1dda27d43a981d9026a2b12091c1b108ea048c16a80ff157106c6485890311ca236439691b103623bb426988f685ab19c423a82ff029e29cc19489ca853f0ef41db84030ce20e3c23a80d305aa1e34851829f03524b240d6438f9216240c1c788e488072b3428a923a85ab100c54388e514e60b540a744039406100c0a7890b071e240a201caef15ce0e3e396923a8657005426b840308f20e3c35484c9125a247449288d30ce20cac16782ff01a61f1483e846700ce053c25e892e88cf0edc1dc83fe871f11e42338017005203bc1c78eed0daa1b4c3e4438f871e0054014801701de132441284790d52193c20180eb09b23d9c039828306a24b9c2d984e4871f005426484790d52100c075838f04c60054014801701de132441284790d52100c3a984d50a620e4c1a88f688a6325d436f438f904a2cdc51a8a83071e2b2433889a709b3135443a4479802a0edc1dc83ff080603ac21084d91dda21d415c847908ce0054039841d081a005c012841500520204077853106a217ec3e445318052005c00a8073010203bc041840301d6108426c8eed10ea0ae423c86f1104a0d444a384e48a2b2b54566872d14dd13960158017039e0f240d68f7489b3108400a83b70772296433d83ff0ea6005403980831485134e33d83bd076e00ac00b85ab0b621b94873447988ce11e477683bd0776283c18744798842119c20180eb0d6e01cc1de8017077600a443a847905064b9c1878a590db619f433d80f7035a3bdc1c18eb888f303ac210840310ea119c00a86ed08f20dec186864b0e46191223cc42100e6007c20a80ab061e02cc0418a590c964b9c33d869c88cf107401483bd0776119c50790f888cf100c0758eed083a00a40aa86a9084221d415c801700e600540158a590cfa19ec07b81d108ce192c60d828309ae06b44128eb888cf107432444218ce62962201c4030c9601cc3ab83ab050a09fc97387ac880701cc60d827f25ce0ec40d68eda879b01f41ff43c98fde29142e78a1487630ef41db91ec87270cac48e831914290cae195831512410e3e2b08a82870711cc8668571080503ae35181b3002a01cc1db801700520ee41ff895101022bec52c83cd01d6204407a8383136606b41c686e90c96065e0ba8196871b0ee477d8ef514963ae21c1c01500e6254457d80eb14850dfe248891086e30764809436f883e10340158017004a007c014860d21ce07243a0834303c9069e1b78a8b034e28621b7c36f147a0ca44f0436f866216b21b1c41f081a105484e8a690bb90d5603983b7050618ec1d78ad325cd0cbe4f289e11396253c0e089c8829b2b4c1db802b002e0532192c325132d0b765438a6f14e62a3c16e8954864b26b44cd89b5129a0b7668882dc8643265c537826913e50b7e33d8614857325244a0872d12490ade2338b36853b158c25942938cc21dca140c29d0ed23bb2105c20b16120e0c4bd420b8416258c29e895e841715042a28ad88407242431841b3877a0eec0d941a785260cdc2d6414d83920eba096c41d0259052e20f840d077a0edc65b412d8d02080a075c67b133100560968a9b002a29ac553814d01d62aac39b82db1dda052c39e8aaf034e1f8c42e8362834f00ac00b801f00520dfc15b8ff914920c4c19989590d5e2ab4192414b94d62a6c0758aab0e6e3bb43b28ab506ca2a6c55587371dda0b6c03983bd076e0eec1c987e310ba3d64549867d029619345078f9f050616ac35c414b834e052a075ca6b04be03ac55a414d954e0054096814d0416097e3a08afb00ad082e0968015154e05345358a9b15561cdc16d8eed0e7a2abc12f828106c62194850820b12b2385c189832d0fbe2872105c12d153600545358aa7029a2aac39b8eed0e7a2abc12f828105b60ee41b188631066216c423865f083a10341d8802b002e007c014820b0a620c9428a83330d9215cc7df86990d3610d48bc420b820a01cc0739237132609a4105428195562abc53582db15361cdc54985111eb2218c4198a9b07760ee42b985372465097e2728a6b15362aac39b8eed0e7a2abc1de83bb04be0cb418d8a1d14921a1483b425f95362aac53587371dda1cf45578073233e18744ac820b864227ba0a6ca6b15360ef41db8ab50e5e0d9477680eb15561d9416d814d041623a4272867d071e1f8c42e864d096a)) (q (ReplayFast.packedGroup 6 0x135426184db0d2201ec1b7834301d5048e0128085164e0cc453f40eb883a0214012805706aa10348898017005203a4042841f083a1ad420a855d004a015c391814504160cbc78482271f59033e042802500ae1a340a5407b876e0ef482d868108e2163c042802500ae0ee400a84c9099e1d943b5863514b21c2c3f3807a817b021401280570e46197c25a868b05b6239203dd1e9078100960428073077a0edc0158017004a033c05e8285002a076409186810b6201ec0e482e3160603ac0964123817a01cc042840d050a107c0d940bd804a02141de83b7017a1c7482d40bd802a02f426780248243133c00a40eba4ce0e92067c02509920052038c4e123ee132a012c07100e603ac01287490241009603880cf01aa03ac039802504fe053405e40d586f20bbc3a283a8804b033c0388379002e009400f80290772271c1d282c105d60dfa067c0eb00e2021406a874b019e048c599415b83be18ba09ac15b15a225142898b0481ab01c407580d50e8a1d243918313026a02f20adcbf912b624b209ac3b715a60ebc0d485e881ab0de40428eed024621a40b6839901aa10fa091c07302430a1432240eb810a03ac039841f081a0a1430640eb802a0764038816d010a03ac3a489b3019e2382075c0850e3901c60428073024201c43ae875f002a254409a891080e3005403983b7077201c404083fe80e3021420e80eb024601cc0908761050a076420f815b032e296435a833d010a01cc20f840d0056005c0e48c1b00e2183a0cbc085083a103429580eb0246056c4dc8196824701cc0908761050a107400b83bb082a00a41dc80f502460b8c0d8415b80e60214090840d01d61d84142841f02b61a0c0d9c60f183506c61d282c706ee158c878415b810a1074206852b02b6065a0d6c3b91eea45b47bf4197810a17740ba88d3125a251448e891501a60cdc75e415b810a107407583b902421d8434384e100e60a140ec83bb082a0e7c60d80b50c6a49b40ad809d0ac6451c259415b8056007c20a80ab03de447c26540eb810a0484233875b00e6020c0758085083e103401580170c1a137c0e885ef035a3bea075c1210eb6107c20e867914b21ad419e80eb035d048e00b8029143503ae17780730056005c01480f50cf21c7487283e100f60e9413f8b30817b0ef41dc859111fa290a042c6b700e6107420683b70056005c012841500520ee400a80eb0246021405e8eed15862aec4248533099e056c1ff856d039e02040d683c901ea0e342fd864b1faa0e0c7ba40bd8c9a048c0758085017a0a0400a807308ce020c339802b002e065c1f081cc832f048c0758085017a0a040ad801500e6119c04186b1076243940d683c91de1056e3548420817b005432682df0e9a076407580170056073403983bd0772306c13e86390b8a02f209bc6770baa174459140bd8372243a042c08500e60d3409b80bd0eaa48aa09bc085069a01cc00a808304fe42fc32683aa817b02141a68073024603ac00a802b002e02f41d587510c9a42fc0d883a505c607241d88a42817b048c07580bd1dda096415b40bd87460e6c20a80eb00e609e4091841d0056007c05e85630aba4b5c09a81ee817b0ee400a83b7079a1d4420f807304f20d0420a80eb0c62021420e83bd00520ee405e8157072a0b240ad40bd869a16140b84085824603ac039841d0052021405e8197050204dc13c83a121f20d040d984c507aa24d20d9c9151232086449041b180e6020c14083bd077206c209bc12301d602140cb8281002a01cc0ee90bf01060ef41dc813703630b14538815b8b9a244209bc085127a048c0758085032e0a0405e8137074a14a416181dd0a1e0d0420e83bb082a00a41dc8155085e158c259820b1f5a3b2c0ad8f6e832f02f433980850d9624f205ec085024603ac00a841d081a005c0148eed056e19cc52c84cf09b614b40788363127902160ee80eb00e610541dc80850ce61d3421086930c7a1914160827d154102160ee812301d601cc05e8eed010a2b0a05ec1dd024603ac00a8073083a0ef400b83bb082a00a43918755141e119c03380811c1202f433f81b30c2a1aa43698155032e033407884b70aba06c40c98c070416165436f8fad0632295a0cbc41d077610541dc8b07121a13841618981053902f609183bd017a2ea4369891a817b02f4162801500e602040ec875505ee00a400b80ef07760ef45078025003e0ee42698491032d02f600a80730102048c07581d90eaa0bdc014801701de077470483bb077a283c20e841503fe134c05e8563095243e40c840bd8056005c0e7801500e6020401480ef03ba382420e84cb02a20a4c7d68ecb017a3dba149c41d0052054476591111d3e05ec4b341ff802a01cc040812301d600a40ee8e0900ce0eec1de8a0f0eaa1c8c0ec841d082a15740ff8293041507fe20e84150aba00a47d681ff0527064c0aa86a91a3a13820ffc029002e03bc20e815103fe1974327867d0a2e0c341c941ff876e0eec2c0849907260b720eec64d03fe077409180eb00e63bb456182850c960eaa0ffc01503ba076400b802b0bfe073420686b700e610741db8025082a00a41dc874d084217ec32583ff04b2133c2b68eed0d52020407881ad079213941c18fd483bb048c07581dd0c9a3bb412c8aba83bb048c07582b70c9a3bb20d8c8d3128224bc14989368247) (q (ReplayFast.packedGroup 6 0x1b1c05c401f8866007c42f402ba66e304a014c3f92439005e07b84d101dd005652a8073002e00a404180148053119c00a40258ad6366200fc7f707bd005e00f8017002a009426a8a42804b02140128057002e007c1de83b90ed61d9c34680290b8a1c2452c40299622268458f40178056048403d80250056097c00f808500ae1c8c3468a590d2a02ac05e801715aa2b044cb8ad114de24b433382d701d5005e0128071015602f40148117002e03c4042805700561d6409a80150d1a296434a841d04be1054261855d081a14ac39180d10cd2033c5398aef125e0b64075c333067503465a189450cea03447c240cf817a02ac0158085004a015c00a83b707721a3452c869507fe019c26180710eb2097c39180cf151e184417e40cf85b2079c3c5878d0576211c4a48333200902f6042802500ae00ac3ac80ab026a0edc1dc801507fe019c26180710e4629dc55e8b0515b224cc334845d0666034423b879d023902ae042841f083a0094015825f00ae00541db83b90d1a296435a8759082a130c2ae83ff0e4602ac05e80eb16122c1456c81c112c502f6042802500ae0ef41dc802b04be1d64038841d076e00541ff84150986157420f868d14b21ad405580bd019e17240ea91bd00f61c8c4cb8a6f15720c844f982d701fe16d2075c085004a015c1de83b90056097c3ac8071083a103429583b7002a0ffc20a84c30aba107c3468a590d6a02ac05e80cf0b8a18e430991bd04161a54033807b0e4603ac3808a8f168626d4508851104d23f7a075c87d10fe41d4419811f08e615ca067c96b164e2cac562821315ed02f60428015076e0ee401584c3004a015c3ac825f083a0ffc20a855d083e1a3452c86b50156082c042802500ae00ac3ac841d04be105400a83b9098615747e085bd10be3f3440286350c7226ac7e5912b1f4902ae00f8085083e10340a2819300fa183c287407b83b20052038c085004a015c015875904be007c391801509b6130c267890711e6242c47b88ef11d619a428882bb0d2e21ac2ca86c48057007c03983b7077200540ec83ff010202ac012801f0dbe00540ec802b004a021402b8765136601c400a801f00f612dc143407b804a11d400a83b707720ffc0338073010201ec04280570eca02f400f80fc817b021401280570e4602f41c5886306260c6c199907d03ce1f04527892f12be1abc556407b803e021403d4071802a01cc1db83b907fe0204012808500ae1d94238807109c2019c00f8723019e11d4075886304c203f609b89ac81d720cc83e8085004a015c39183bb0772049408f80fb01fa11cc25989630a6e15ca067c01500e60edc1dc83ff0102007c055402b802a01cc1db83b907fe02040ec801f005602ae48188f70baa2362015c015010a076400f802b00f726c41108b3a8057005426481d9003e00ac5608acd0baa265a015c02508ea01cc00a81d9076e0ee41ff80670102021402b8747099212f42bc807b02ee15a400f8723083e10340158017019e2a1c58a8b3f15ce03ac0a784730c1e0734704859501563f92075c6970f1a211c3c789dc819f00540ec84bd003e033c4cd85d515b9033e00a83b7077201cc1ff80810992033c42c90630cd20214012805700ce1c8c22e80ff0ee6127c066847300e600540ec83b707720ffc0338081010a009402b8747099212f42bc807b02ee15a400f841f081a00ac00b860f039a382431180ab876e36646b1407b803e01ec055802508ea021402b872301fa04943c98865019e2b3459d8b3f03822b9a067c085004a015c3918261017a2b42055c96712e617544a6407b810a009402b872311d6240c472890b11de1b8446a401f876e007c1d787ad003e0d9c00a83bd076e16c434186810cba4b6c1d7858f010a009402b872300e6005c01483b906aa076431a83ff034e019c04080f500f61f9c055835306b643143b284bd0a2e085c19286f904d64ad401b80391ee502ae09681ac80f7007c1b3801500e602140128057076e0ebc1de85b10d020ee41ff80810aee1384254868303b20bdc3b28711059607540388029002e03d4033863524da1074206911306aa1974391890f124e01ec2398acd14de265c3ed86e703f901ee75c85db1d8d007e042802500ae0eec067807b06aa007c2bb87650e1a1c2c930863e80f70054042807312a2107c206860d0299007e00a807301d60edc1dc83ff01020764042802500ae0d54067807b083a1034889841f0056005c0cb8635029649b40e4801f0e8e1ad41a180ab1e263eb478b922f1f2e200a055c90f004a021449881230ba6263c19889b0803f0214012805700e60eec00f841507721d9427080710966451c05580b4832f01cc042802500ae0d5460d414b87764982075c01500e60edc1dc83ff0102019c0ec8085004a015c067807b083a1034889802b002e00a407880eb097a052c0e4819706c616ea0cbc085004a015c391892d18c224bc4a088d308e61dca0a5c085004a015c03d801500e60edc1dc83ff010203ac2b48029002e03c420e840d2226163c31140eb810a009402b841d081a444c09a8ee4819f0054042802500ae01ec20e840d2226163c00b841500520ee434683e109b6130c26a80cf04be18d42ae87e701d603c409a8ec3025b00dc95a40eb810a107c20e8025019e097c02b868d14b21ad400a83e10056005c03989510392) (ReplayFast.packedGroup 6 0x177c804416787fa2cd401f842b0c6e441c3f08f650d0211f42ce865b02ce063e36c919882cf3adc76d8edf056a05d42ee8c7c809f013c7324015802a1f320a7c0150f29053600a908c827f00541744103802a040a089c015022504f600a83c6826b00547c74131802a43ea091c0151f31047600a8ecc820f005488a40f3802a1a92068c015204d014e00a8c5880a300547fd4037802a109a016c0150059001676e80d10002013c7328005027e12e442f8805166a3b944d58433076a177c82c86590bea13bc77381231dd90016774804f1cca000400283fd15c9001609f8edd1db607dc2198225000a013c732800108a2024c215803f166a0ff483681ab1dca0f443c28c4708e2187c77340059d3e01443db4001800217b40278e651dc2382474f8053000a041c10380f3006e3bb431c939f046e455a01bc0011dc2013c7328053000a041c2ef8207007a1654219925510be00dc4028eb713561fac15292670be20f0401386bd08e203dc0b58ee4820f3b842f684331db600e408e400580023b8421983b51dbe177c117859511ba40dc0028037107620fc4218eb720761f3c3f6880b04460f0422981070a1a3b92079cee101e63baa083c2f905f6446476540f38bda382408340539dc217b47048e9f04763b7200fc503279a1952001cfcf1f91000600f804f1cca3ba40008003085a1bbc9498025835a3baa001cee500023b8421980251a563ada000c0151dba053476d813f0bc6000421693b70b4a167c5858f8f01a1000676e843310be200c3c0819f1dc2013c0a68edb1cca3b940b38eb7054a499409f803d00a611440988001010e41140528209224a063c97c92631dce056409a400188a23b940b38eb7054a217c40187f5100a1fac3cb882302624c7476584ef0002163c1e283c1000611c4079926324620564941813d224a05dc51940019dca04c498e8ecb09de0a9401e8433207a072c57c80270346020c238848f08fe03bc1e1865b02b2000436c851b07ba4bac304856900d2126c27140f9818e498200fcee1029e10cc0278e651dd2007c75b8037032e06b477580f9085a0f9a07cc197009e399400f81ad1dd618dc03e8e9f1d6e177477284730c3e03e477341ad80fa041a0d3d17f21f1065e00f8eb71dba3b7c219813f02ce3b9442f880510061e5c3c08197033f215474f4197802a10b47c784e709fa4d247654167806e10cc23991c4827f3b74219918b1dd5007e0278e65003e01f474f8025085a01447fe8eeb21764a4c2d2859f0dae2c2c32d911d0902175a012c04f1cca3b9403e8e9f08660ed40838eeb0c6e178c07c80691dce4f2c6cc84e9004a201440181771d96276c060840b082e05440ac8662820f1e0c74f401f9dba034400a8edf1dba007c0838eeb0bc610b404984511f1e3b340b384f909f63b9c42f82271d960c3c930880b05f61ef409f863521a104fe76e8edf1dda0eac1c4856f04e2372c6e38dc90baa13546e641078866115c40287af0646041c9bc8eca803f3b9476e801f01a34a1474f401f809e399401e8edf0866024c0298227032e3bac2f1845110be201440588030f2e1fac3de87f501a23bb431a801f0002000c1ef813f0b6e067c765862f0c5a0f040608253152a220c238937326fe1694155868d0dba1a1a00fc01510be202c3de88050f2e089c0278e65007a10cc95a819f003e002409f8ecb018200b42c48da0833f16dc2e890c10c5d034642f880b105e20143f586bf0ae20e2406887390baa174c1e28001003d065e219918a81f3178c07c844d1dda276c2b888032795057e49a8afe829f3b6c0a6d16d1dc1052e8c29190826f201440187af0f02111207cc5e30c6a03e2012c17b004904d6238861e825b1acc187412589d215ac28e40fd88da4982036c2351dbd01a61478ee4809f013c01990f51dc5013e76d8ee300da03f4027842910be20144d588031df2177c0348eb7006245dc934822f1dbe174424285f1087a1adc2ba92251dce4654765406980da3b6c77180fd009e177c42f880513563e544a984930b1e10f481684d7045e3d6c76f404f9dca10cc42f88030fea471c403877d100a26ac77c85b9009e0ed42ef90590832473427384eb09da13bc76f8ee71d96049475b803124d201a42e880ff0be21274360901c824b059451793b10bf23a7a091ca371d9501b676d80fd00da048c87b8ee882473b8c0278ffd1dd5048639f919681fb03f4770411da4aa3ba207ed0251dc503c688f883480db3b74771900d1dc6047407880fd08663ba476d885f1df2202c40188070f7a1db43fa877d238e07ec6a585bf00da00c408b80ff1d6e124c7ca8f5b0b1e3b7c2ec823305a20b84136827104ee1e2a07ec0fd1dc2143c93487e91d3d047e31a8408823b3b8c0788edd08660ed4774885f1df220144058803100e26ac3d787bd0fea1df48e38ee5023e001425c85df023a29b480b914b033e4164138806d0d821aec2bf823909d60b6407f81d2823f217c4028ef924d204764d585d1202d03c677180f1201a3b72078cedd01e210ac08e80311db61dfc75b411d9a963b8a078cee301e23b8c6a580fd806a3b82078d0251f410246048922e81d7194c28440d188b60e2451340cf88ae20144d58418817b02c45a740ab847a07d41128424810b11a423590f3155101ee361815e80e7177c2f840718e521cb46124057816a))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc129815908e23b9c0dac61f1dc9067612888e30c6e11248b283850312465c9d28fad1f6605040bec5dd02ea07b20a0c041018203bc129815908e2047e30f8f1281431bac307409b91064a841854091a65211242e1862501e101ae97790f2809b2e645cd83151739012e31280a0808717745b240099db600240f340339616230c590400b81720b62004c00100d610d404886a70066010c04d819d00120844059823517060fdc0db4009833a026c035809107d6098c21a86a70066184c0fc81b7023e0a642ab8805100e1e5c3d287af0efa477c8188ea51d3a002c004804b009a13c417d814102fa08ac0da821d052a091a14cceb31ab23b620dbcea71ab23b420cec091085a04d427d84f905fe3b8404dcb7700d70b540488043061a026c10880b3046a224c08e8f0900d63ab204dc0330c6e0fac18781f9036e10e4024803323be1dec3bc87a50f02026c11b82fd1f5a067411581b520320a642c78f951d8906de3538ead1d4a3a7417782fd033a08ac17d858f046e0be40db430f87d618dc7538f1d1e1e07e4177819d0456163c80c430d85aa00cc0488043061a0844059823511260474784857d1d590c3601983eb03f2482c2cc87f1092e1e9c752822b06d10b56048842d012604d416a811d09f613e478490211e3a0bfe89d86e285fb047401084490bc610b48b2862f0e2617040b3821285df047401180210bc610b430386e90dae163410942e9809202640bb827485ab11242f18637085a024c54e85c115ea1832048c0911db508b631b844904a204d4471855922c9087e2a7857a813b13a42b584350c3202720fbc55b07e902460488ee4813b017c31b82512382027447141db8936151a06cc0b90af62e22048c0d90002010c0f381f9012208440ed81f701720fdc5c141f79e0649e411b821e83b70bf4048c0930892178c31b8251153a024447186310b6e076c50f8ee083b743842ac8ee681b3000402180d90166076c0fc821117062bc45c786351d6615c48bd83f71d4d076e0218e610872036473480b303ee08445c7863505aa39d206cc00103ce0bbc17f82e9006607e41f6920b0b323ab43f680d9045a201c023845b1d66076c1158ea5074215dc404924285ff2bc475342ef83ce00041748af1001e3ab2174c1e7245e201c3be803303f2477c74f400f90a60fdc00780190f09079e0218e64812313a42b5843504a218dc0488047245e470461681e71005024604890308087010c76d42d989ba0292021c0012052000402182d900720bbc77342d985b23b8459a8ee485b3142c7738ee108562c3c1fc84710c3e441c84e42b580fa3b72021c043056a11442f1800105b240a41748ee085fb408476e42f9a41e1e8a177c599086a4ad2170c3fb1ef90b761fd926e850702d416f4043800240a402182831db63b9c01c90ad0fda201c2ab8f151dd90a0e0218b351dc1010e000902900860b7414142df80b222ca141cf471e9e3d4401c82de83eb40a40004043800240a416e8f4d03ea010a01dc03b04d106ae2818b731106436a021c00107f61124107842b008606ac2ee82830046162a16ec001205210e416e82e113a63e6a170cedb05c20b7616e81f505de3eda0fac1f500010bbe177800083eb0fec02c8f7d08562c3c0fa84bb016a4262177c4490bc63b84773806908562c3c16c82ef091a427216ec2dd1db50bbe274842b161e0b642388ecb0a76146a16ec2dd05d33b94170c0391dce0b7e96190ac85bb000422485e305ba24d416c8ee085bb000422483fb24de44d4770828380b20fec7be84a509561124215803f161e010c0d584bb019642648e1802d016a0a0c22485e305b205c449d42d98856097c94742cd89763df20fac42b03ea0b34002913a85af327416542d5a30e202c3de822524ed0b460b987c911150b3601f83fd08fa1f8215dc14d05950ae607990aa856f18248bf9172856b10b427e8134853f00ec400429d889a140c8b28883157d0a4e36887090ec10a1e216813509f6063c2cf85a50fb9079e3ff809c8347103c303404f8346013a04ec45102ee02740f3854a850b02dc5c14281854a2be213fc183030e166c27a90a725c509f62fb826b1bea446c6fb427784824662138c0c301821422134c095018200b2130c94b0c5d03ae07980eb0de9097e04a913d006d094e02080f50be606e211cc02d08da032a11ac1fb1625005609a8015080108ce99a9260845b00d43f983c484473a8c10dc2271d49011604a80c1008a0a9410d93730b4246ca110c3030d69086e4b8848325e1085e2928c948427086c32d420b885a4ab20ffc6c10b2617c20c7c42d0c6a063a0d9c5e7036507f62f0861a83eb10ac53a41dd9e66077479041ef8c6a49020f3c6fd22c9078e35b88230a31077659a8e7283b3178c1eb41d589d215ac41e922e83a7177c116900883830f64000406f80de115a0dcd36122c1068e22681a28367140401b41b181824dfc441907725e211949d841ad870a45920d1c5010bd600da0cfc5e122d5065e427886b0d99063e2f190ce82cf1ba42434101889a03cc027c44d205600da012c639273d00060008ee2800b18dc0c7400180020014027816700fa10cc1da8e9f004a43dc774885f0b96177c7b8911d100a1fec1b684610a86040459a849d1dca207c27787a102fd059e0008005009e00940b3885f100a26ac7748edb03c6) (ReplayFast.packedGroup 6 0x2e48b88a790012094c0b880c101720564413847f0cb6182436881e9031a4f1c60540d58892178c02a812904964c9c14180d48253002409785e301aa41ac15190fd008206ec85381290c16104c05f814d215d035602a80b901a9056e29f815b04290356004812f22e203540d6c93516c904be09785e30892091a097c009035a03be077820104120b2c08ac059022903be02081cf004e0684077812f21fd06b600481d7008206b2123c24b057e0b140048055048e096602c82550505092e1c283810c61091e02082152206073c013938b01de005c166422b89920fba0add00102b5085e33e908a822b02fc255812925f204520ebc0090082015405c8b65126a259406080ef13c641520d6c1cf004e068414941a78c121ddc57c41178c6e11241278117035a238a0c1c291051209440584151a5de054209ec47f24c102f601181c8813b3eb47d9856f042d01960208e6d048d0156032902900aa05c449a809d01620962032c009017a16940c180550892027408b813d00ca44bc290413d832605c449a80090c6e02c40d382b6817b060c224809d022e01540b889350c6e00248bf824b017a04f4103820527a202c425881d70ace18ac38683a9051904f600490bb082618dc8bf86090bc629f40e589390cfe279c1448291016244040cd870d0279066e224862d07ca159a05ec5370c6e00243048449022e07044c08191121a03ec25881050396081c05880bd04562d745a28b6116a61284169866f1032428c0cd424b8c6e00243048171126a11240c9824b040e0814058890d056f2d2c11589a4849729f40e589390cfe279c14884a30161060e02a80090892027408b830902e224d431b82b705f20bbc0c182ed00b2081c21d832705360a6412580231ec1060e00484490c6e045c17c8041130210bc87e82c90962041497c818301d206fc0e1810716ea0b5494542ef83260bba17cc0410036009c05f93d103920a8c165824b1ec10bbe9da82ed8162222c14d819d05460a4417691da856f00240208449013a045c02a81710c6e42ec989860922fe104c87e82b713c600b414d82cb0326060c96b810525f203a40dd82d5a05202c414884c9212e2a2215bc0bf27a50a6e02089e30531045e004811701fe081c0584299859643f4255812b0229091e02091db236603dc25d801707dd058676481611e69015602a824702ea177404e90eb04b318dc5b242478012015412c80950c6e010406089e3048e05040048637012a015412c80c10082278c123819d013a072400e9029053106d60da8d57053636fc18e8dce85330304281844901620a441458299243603d49b782b38992490a14cc50308921c3482982b3030a42ca14ac095018201044f180d5052704ac077424781824c4c12342598c6e093c0c5829c848f4f0c15b423581921f2c119cf3b1e463cd42978e7483cf32a462d83311925067610290fd00a103260f3856f0ad63cd2062d0af0595018631b8013004e031406481c903a2498410293d1049610c202ac09d0c6e0024030817500aa06749c881a70a4202c20cec609033a243410290d8834f16940e189b9052106760d3860880ab01840ba85dd00aa0274224800922e208ac01e8207033908ae05880bd022e2d4c19b831d16d2297c5aa406180124ed403040ff8c6e093c07f421da462498c52341f99dce10d430f8455100a1fac1e08fb6836b0e1c82e8d5680c3002404a80410182278c02a809d089218dc8b880b1022e01840ac81b50892002404e80b1022e18dc8b8818c836b0aac15189e901da43f41658269020e06ec30482b70522044454482590eae13820c6c009008204ac07a818d08e206d20c6c18d0012010407a88270992133c23f865b036e0a4c0f3cfcf1e5d06de5e38ba5066e0c746078a5f17a506365cf8bc5066e0c745fa8a5f179d0186060804101aa03dc077801709760fbc00e806127a2072202ac095013a002431b80551d120164103818d02ea06dc290939105ce43640f341b7801200f41039171033b49940e581c90b4a009c97781510f560fec0c1418d801201549da8e8881ff45941bc828880ab3eb40c6809d0382019c05880550bba05d45ac8b5f0af612f426484d509ae1c8c5ae8b5b16ce33145a2845d096a03fc42c9063093d01562248009013a019c058811721ee3eb40c680950c6e03040ce82b700aa05069c48106822f18dc127916506f20a3202ac095008203044f182b70b1e050408b8f0f00aa3a920cec43502ee1154401878108863a920c6c56b1f55060e224863702fa093c0d6417da5ae43f47be40d58182025415582a325de450c87c90fd020e182204ec183126a05c4090809d001218dc224825122ca220c4718385274a250c3899303031a1554144921b01aa2e2c8fb909f02fa06747d9409d830600240b88121126a18dc224825122ca220c471838500be024c0ca82c3021602740f3831f036e488a0f3c107121a18220dbc31f0e7e067619a8c64813b3eb404e8faa824309444718637089245941c28009274a024c090871301e208cc989412180820e140ca814d25f206fc0dd860902420a220c1c0090c6e112412891651106238c1c293a5031213d40c1820505120e8c90d80d5171615ec8cb819d036e17740ba817d00060d720dbc009274a112431b825111c613d41028289074645941c2921b03062e2c0c480410182)) (q (ReplayFast.packedGroup 6 0x9c0e882e515da0ac48248c9d03be193c253935c83cf3ecc0ebcc21183e1ccc5f0410580aa014c04081a508920024082817c825302541684105875617740ba8b57169a2d84445812903ae2da41968b53035e04120ebc6030572072a094cf9f03f63a22026c1290099069631a817d8102014c3144127807a3d0a048c20f02f902060488053029a01640408f7d098e01fc0ba85dd055d03ae0098e6c8123178c09381d70c0600240d2814d007a014c104890d03a2008c7418083089249bc31a805503ce03ac04880b483cf075c2248009034a0534104808324de1894100805526ea02d20eacfad03aa3c4a0ebc1a500aa053405a805901063df4224926f001208242f1819923a106de234846509c1049e0298175024d06c6782802c824f182431a80550756014c09381af0c1218d4224814d00aa0694041926f0c4a18840d885f70bba075c0db8f9f066233743968ce083af326c64c8725192d06de1338c730e6631d20d8cfb302c2079a0abc5710aa5049e004814d0c1218d4029805508920eac2ee80b50362055c104808324de1894310809100ae15ec4e681271f6619049eb41b1816a112400481570412020c10084f520d249ba0abc059001200f40af409b8892278c0ab8883013618c41838256834b00240a6803d00b2057a0ccc44904964c9a0c3c88325420c220afc3fb0119053602a80b8828f034c27941278e4231e4640831b18f503be3da8897119e0352038cbe700e22f945f140ed96aa2d9c5b487e516ad03a61fa84bd07e1039e22480e58c420b72071c449095a13fc1fa86210acd03567d382271f65031628092b2814f30246068127178d01e6224862100f20fd2031c4490c4207da02ecb6908362d7a029c05d00120354029863500c60154155804120d606ec16f8059016a01fc0499329005a15ec07193c880bb0024029805900c601740538170817f1ee46f58e470e5237a202ec05301aa18d4031856d00120a8c155805522e20314072893501ce017444580bf214d039e22480b500ae024c89280bf817e0a6a072c009018a24d4151805900820394097819111160a7c0dd814c81cb0a8c8358201010605f2062c059014f00ec0dd906a80c7014c02a806304b2018c0298055014e05c40c38282814f014c83582df0012010403f8e6d23b5018e004804100a601640778171012a030401d89e3043a039c031906b215e429a031c00900a601040778171012a03044f181cb04120fec0be40538012015402982a3014e018c10a8a7c814f035431a80530ada00241558055017245c405388f1018a01740b880df01da4bbc9bf83070d41017602e8198818b015405388f101aa18d4029856d00120aac05c91710bc60e141be80c502e2353407680951d06180c35a86a0818b066406092ef02a9029e00480530546015405c804122e2031429f81bb042a09a40af80a703be05c40c8893516a2051c10c8b54818b035431a80530ada00241518055008245c407481a502e2037c072809513c603120d2c0b9028e27ec0ccc935242d04162ea8b6681d318d42b680090546015402080e902e2037c07680e5012a278c96b82cb09c206142bd40e98172002431a83ab22e203a40828309126a2d5c5aa831702bd041615182ab01720eac020809501824bbc4f190f902aa0b2c44181850af606ac06ccfa7000615ec05c80d917be09ac5d240e9854604bc0208fb30c8206640c88935059202fc0828b5f02fa132407441999f66190415182ab0756010404a80c125de278c0aa82cb110606142bd8fd8825f11248d580a70c4a4b62029c0092366015409788f10012010405c80d50c6a0eac8b885e300a606640ac8171012a03044f1905513da094c23881a50af6047c0db882703624dfc52f800303574e6c5f341a5856606ac068419981720eac0a389fb126a2d5c5a98b55062a3b7a0a3c30b0612193c02ec0c102a1014e02a812f0a7e23c400480410172035431a83ab0bc6051c0cc8191012a030406889e30c06415412b8af900a60acc0d2805d1f3e3ecc32081cf97be2edc1338ba4828f015447880b9089200248d580a70c4a0bc477983f5096e094a06ac0d505be035402c80550bc611240a3824b04aa02d20a3c0d505be002406a8059028e080410480831efa12ac1654147a0d60352094c129063a4822094cbc106522f3208fc11f1f59035606a84490bc600248b88129028e0aac06f81a382e2092c9bf83070135051e004804100aa04a447881cf004e440c06a91710892068c07a814709b6131c7be41a382e2178c12581d70c620dec9bf91550cfa068a0ebc5e30e1e220c38a91550eee068a0a3c0550252178c224824b264e00ae05988f1005504a600480d522e2051c09480df03ae05c20f4ccbf0c61075e15593b926fd00ae0158b8e828f015406a812902e2002422482a301da037c1558041012a051c4f184f50c12095c35086a322c9069e40682570c610636224862b042e118c1fa405d9786017418d832d178104a6004804101aa015405c8171012a03044f1812910da063409580f4831b05c40608041012a278c8b8844904ae459414e88830362455433e91e7158d04a600480d502e20304020809513c604ac224800901aa05c402a80c1008202544f1812904ae4594097853f03321c4c38681a6825f072c0044129801203540b880c1008202544f1814500aa) (q (ReplayFast.packedGroup 6 0x5e22485e30076013400482a50082104c02a8081002e299406580af24ce278c09592310992039200bc03b010202e400486090b4a103c00b82a522e211242f18353018614fc478815b032a0b0409982f301fa01940348c0a81fb11242f182a5008203d4350801b0d5e07a2061c03b00120a941a9804d0102010430485a50892103c2099171015e499c4f1801d018614d403280e580d201d2061c2a524621a84181812a81030154004803b0c1211242f1804d0826103c1528041022e0be44f1819d0256499c0c19231067e0e74267813d096e132435a88510c56020403481e0810303340d48d951b4636946aa87310cc9015601d860900aa02e45f840758172302a032c57b0ec611fc83b4055841e00242248413022e0be40ce9267003a0fbc0c1839d01220b2c08490ae809b002401d82a500aa0d641ad8373009a18dc30092c1207a14fc175917c809b002401d82a500aa0d64209840f002e01048b884490bc6182402685a5101a278c061907680ab00ec00482a508921814032404d8892178c01d8009054a0d6c02680cb01a1013601d8009054a0d6c1ac837305f20e7409081930531005e1528041263a03040b293b125e2450c00b84bb012248743d540438c4e1fe4563403b8012112402a804d008600f401d808101fa039400485ff0c6a0eac093939100e903f602c8f43098e03b61fd83ee81cb020401d862881030154040914901c9039e02c803d005a03f487940818076010c02c8009007a013404081c32722057a040c03b0086002401e804d0b4a01548b8844901ca18d4300806b02e6020494391be81cb010c004804d00aa178c05a809303320394107809da25e0272072c3fb0085027602c803d011a3df40de8113214d00ee01d8055229200ec2248043001201542f18a65074a0824835403b8076010c004804d038641aa03ac635013900ee004804300ea01640268171007606f483540758086002402685a500aa01d431a85ff08761a4c040809d81ce0392040c00922e21694300806b0c6a02d449a8135002a039c096857b063e027203ac04300aa0b7c00492650876002408a85e30596066405a4043801201342d2805522e2010c300808100d605cc8a48081009a010c2ff86010c6a00242d2805501da06bc15881bf038e0b0c07b80b300e903de049805f047204d2076c0810f92013402185ff0c0218d402a85ed029a04a4879812d036a3e7c5ab8b4f04d603b49438b4c81030154021863507560202079c8971dba224c132889a81a3004c0434081809a010c0688601001216948b8808081bf4a1c46340d1829a013402185ff0c0218d400485a500aa45c403580df0042030c87992610d5a0344009928701c9037e0049171009a1694021860100d605342ff863500aa021c068c56d00eb24d410b8b6916ae01d45b34087808203dc00b91db041e41540e4801d0599010e021817500aa021c2f1844914ca294402680090082032c06f80d10392008c06a40df8012010c2f1844900aa021c06580af14ca01348cc84130282002402185e3089201540438041019602bc8cc841313c64c3c05c8a6514a201340e480f5003a04f40b88a6507561c2431886b5028a32fa057c0df0025021e021808702e9026e0579386810f010c043809b01be002415184490bc601342d291712332104c08381a321f9021e043809b808600248b8804d0b4a18140404087810e06d48cc8413261e01540048041029a010c2f1809b02e1021e8cc8413261e01540a68043009a11242f1808701e6061c8cc8413261e002402085e3013703040a2886d013503ce004804102b211242f1805522aa05c4125814313c603cc0b4877103b103ce08f84710256094a06ac009008211242f185a522e218140a7810101e609c409e80f4810301ac0b8401380264cb2021c14d0102010a068c2a30bc6112453283a4819723c4175815a810300240268081029a06b2052c0c301ee005c23288ad029d021e7cf81e7250e2f845d5826b171d02062d2917125de450c14a407989923df2035c09500d5014e22480a51f6a04ba026c04d00120694040805300aa05f4068817500b201e41588653121a06bc094803d089204140dd802d010e1f240658f05169e0b1c1fa80d5074e188403840878376016403c890d25d606bc094812301ce021c09d837702a5041602c803d21490346029808102fa0134004803d034a01540e8808902ea0342072c07104a90346068860301ce0eac0b0828302620a32044c05907f6022426382f481a30eac22480e5010f01c410e4079807a08241738086809b06940fb805500a60204094844902fa180c07990ab21e61adc08287b50bc601e40ac81730292034402681d480f305f402a810511e2014c040812903ee180c87981a50012112407990ab236601e412387b502c20a24146c7c916ae2d9c3968b6a8513014c04081a500aa04143da81f702fa04a4224860301e642ac0b088f121e600248d98079048e178c06882838bba15ec2928b5682c33ecc0b08b5716a60ca45a7425984b22f820a3cc1f16922f240a38bfa84b3307c3968c2284ab3ecc06a8b9d27022eba0fbc05302ea01540d28105048e1ed402980810bda0874038888303ee1f2407641f783ee4bac0a9424793da3274261820e843b3ecc0b0821796ae2da41988b4e83ef23c429f84490012178c97581550026) (ReplayFast.packedGroup 6 0x20487983470192023e6088c0d174a2f4c607808f0cbe45047d34081918e0204332889e803702cc01088b91116006c1528086810326fc46540538056002401d8017212245c422485e30c6e001485d929320ae1694017834d069601ac32d863104f2029404d402b8076005c848857b005500b60c090cb01bd00ae00b802b0086002401d90910892178c0168fa700a6182c30786eb0db2028c038850908d232740db90552582072c53e834f07ea189402a80b9055101c62f180090c1e424474181350022008c059903d03a201541a7888a80a7005c021802d001200ec00b90910b4e163c1194043801200ec8b885e3012a43cc282850725de4984050402d8056002401d8017212211242f1802d0c16183c37586d90146010c879850908d232740db905525c629f41fa862100e202e4029407181662a649cd8fd90e6e309a021c01100460f2c0e688f1232d00b601580090076005c84884490bc6010c36c802f0bfe09dc93090f308da45644f1802d00be0664083831106a205bc09580d4805b17fc2f1802d21260afc96981a6805b02cc12c91970c5623c403a802d1815010e004802b0076005c84880c321e6010c02082a506a61acc4fb80b90a1209c407c807108ca136c07a4043802e002401d90912332030c87985a5005603ac02180fb010207140de853f01ed03ee2b6869306a60afc359831081f32fd45f5873517b903ae05b816f213a2da45af873516ad030e00880230bfa23b2015c03b002e42442bd8009002e42ec2c7803b212243dc119802b001218dc00b90bb00760014930881721e611b4032c6370012045c0ce8182805718dc00b90bb007642449438182802f002401d84490bc6005c36c86050c061b94015834b20ae072c406863105d609cc10a402b801200ec00b86eb0c0a1b9405186030bc601948cb8199022e00aa032c4490bc6005c301803b0c0a1b64375840f001245c440680650cb6030c25280e50a7e23c457691b307de1324075846e81cb103c86c8a7d01b308ac23740c380ca002401d80170dd6181437280a30c0602e412c80031815028e2b687c7039501962f180170c061124318880d00761b9430286d90dd6103c00491710382184c97f824f04a2424c87e82cb0cb603ec25780c707de11bc26480b104b2000c5ef8c0d1822300c16d83650c8d006e0ab8054802f002401d801b0c6e019415080a3133a178c00d8637001200ec03280a3067a0d2431a856d0542180400b840f0892014486c8155017202a684e92168147006c31a80650076002415082a70c0218dc8b884490146189c31089f7015223c442880b90192087c5db80af974a08645e940a9889229f483083f50956129416587150cb5028e00d86350af6006c004803b0bc6112431b80650542014431a856d0102036204fc37d264d02062fb80bf013e00b413e826b1bd61cc46fc40658036180431b86350012072c478927b003618d42bd85e30892006c31b80090c0200ec0e5863506a627dc02882c106b6091c47891b3002e02e40b781ab25aa3e9c65f8003039d0146478853f042a40040ef8632805b15c4054401b802e103c2098009007645c422485e30c12169402882a1037e071c00d833d14ca040c87e802d00ca028c04083ac815315bc7ef40a388920e841cc857b20ae195c0b184e1021a47549e040658bc6203435a80f90595006e004803b0c1201440e381bf03860a842c785e3002e10ac207841300ca006c040856d0af608d2040c7090e1e498487e802d018e11ac16b4075971e030c5d5401b88922034318813f00ea1d9c3b184d5097e009c1f7837b003602a41ab40758ada37c406c40658012182402881c3030501564d78ed880a3002401d86090b1e11242f180170856104c189805500ca032c478815b06b60d4c16082f300ea1abc3c880b902de21b403b826100a20fa45b88bf517ba467c5f9407997562f841338bb880eb1d8c04040658012015401d86090b1e11242f1842b081e0c4c00980b900f22994032816d00ea1c8c1cf870924c2029c252885108de18ac23884d1015e07e45d580a3171e030e1328bb8815f02e460f8bc90ca22d22053c449250101d62bd80c900e901962f1844900f2299402a80b9001200ec00980170c12103c4068065073e0b2c05780270956132405340af873e0b2c87e80b9002618243b085350956029e23792610d6a0c1419f809ba13a2d92032c0b90af6019203cc0550172002401d8013002e182422485e3081e0d6c1a9816f06020514182886d24c2069c4fb80a721fa026c252807908dd026e04d90de814f281c3a182f7094a133423740819be208ca02ac0090076182422485e3002e104c02a8205022e06749e890fd00c2031c085816f24c20f6c1ac835b0d5e080a02ac03b0c1211242f1801708560154842865703060e842bd90570c6209e4032cc0b0006308c3938c2080ab002401d8013089203fc30485a50b1e178c00b842b22e201540c1839d07420e642bd808100ca054484e81ed046502060408c9d1e021382040c44902220f949e0406582de0cfc9bf4055841e112401d80ff004e0e740c14027a1fa45341654017801200ec0d480cd054a005c31a86370c02180c2bd80b9258240f4123853f11e2068416582eb06a627dc0d58003014d005e01d8009081e45c400b86eb0db2181481e80270cb61294026c47f08dd)))) (q (q (ReplayFast.packedGroup 6 0x2342528f05225e498407f86d90e2a0c0c83281e506a500561fd802680270024002803b00260164302840f0892178c1fd820f004e3df425292610e2a0882009c0050012002e15f82c108260fec04e4005801200ec8b885e30016001400b801303de010c00a860f0dd61b640158051003100ae32d84ad09fe3274741821520e100662f180090c1e1b64375860b026245c422492e30542196c8d984ad09fe038c1f78e8300e2155444388ce802b002401d801303de0014005801500a20eb425380ac802b002401d8005002607bc0218017001645c42f180150032007c30180b9094e327410a81cb25820a9c32d80c5060a0d0c054401f8c12006e37583e2803311242568c9d042a039200ac40f001200ec0098017000a002c22482c125c60a8482a91b3002a180c15984a701d20a0431087b30acd0056009800900760a848d9800505824b8c82a8017001645c422486090dd61b6432d84ad07de13249228281213a05bc05c8b64802700140058009007611240099091002a02cc00c802f003626741d68377094e01742b3401ba122178c175805d1d06264407940198076002c00280130012005405990910b4a45c42f18019003617fc2538c9d042a007402e90f2803b225c4548893005a09ac7d34019802a42442f182c1057e0a8402e8e830022008c44b88a904ae07244ab89ed1f4e231c86585ff1185004e00b8005001611242f1840f0c0200645328013075a1d2c05d40138bc61124004803b000a032c532801700160a8400980b9003a00ac00f85550312069a00ec2a10026499c526801d0565006622486010012181420785a50016006425380d7000a11242f1800b009e327405c82150d26075c7d3804d00e9013e12587170acd013664e84490596214402d862b034d006600280b90076181400482a106b60d4c15f82c10892178c30085a5002e002c8b881a9094e00649309077060a069c0b7805f243a04ac15984d503ae307c610865f028d006605c933502de49142648bf0802f002c004803b22e2178c00b804d0c16183c37586d90cb6112425684ff0abe3a0c2ae801900c50136004803b002e4244002800b009a0054059802f009e0eb41bb805d10ad013e00a81310892178c175898100ba158c741862701e500be2d291710892178c065860d009e0d2c01780bc809b002c00b803b2122001405c805500a617fc00480150bc60174741804d0186225c45482c510ae3e9c3b8895680a700248b880150166014a02ac00922e2178c16082bf002a02cc02985ff00aa017627f839080ab3a0c06188971152095c4ab8fa680a716942f1801b9186013a00bc005001600ec004840f002e07bc00d8051075a0ddc42b405185d64b8a00dc017001200ec002800b081e006c3018051009a23c442b92c103160df40b7835680a3112416182bf054246cc9a186250c4249e45b992d50321006e00280b9001200ec00b800b081e45c422485e30c121bac36c865b095a32742af824b0036056c16592c1030a00aa00dc00b081e1124004803b000a005c30486eb22e21b6432d84ad0aba327405c81ef00864b8c1509055236613840c6801b00f23e9a026c44921fa129c2af80630ab9010e2b682470395006e6058c1f0e6e2f8200bc00900760014005842b081e104c22485e30b1e180400d8a650196010c64e855f212e157400b871300264984237847101724cd4015849504ae01d47d38c0b10e20f043f6880723d63d22021c4a70015006e3028601001200ec005840f082611242f184a7193a157c2ae824b0e264eb400bc2a1037e071c15d4005801600ec00491710892178c00b801b000a42ec93085a5095a13fc02780210032036200dc0090016005c31b803b22e2103c00d860925fe1bac36c865b095a327408b90fd05960acc063846e8037104c004800b002e00ec302811700860e7487e801b270a129c15984d7193a0b2c02687130aaa498406390ae809b0e742f18637193a0b2c302840f0336042c0c2846f24c2031419f81b90135010e08b84490c6e00240c1806503860be41ad806102dd005e01d800b0086178c0049171002e04c400290bb252608b493085a5095a13fc0278021009a090402a897c808718dc1d086e5208d005e004803b0016045c20784490c6e45c400b860925fe1bac36c865b095a32742af82cb223e042c0c280b1009a00aa00bc0090076002c08b84130892178c31b91710b4a005c1ce801b00860144389865b00ee12b40ce88510c560a2a028c80d27862dca021c0090016112431b803b002e0e7400d8117081e104c01582f9033a129c145936d10a100ae84e816f16c9006e13c80b1274e238a00bc009022e103c20984490c6e060c03281c5037a4f4408581130abd002e01d8017212215ec029802b001200ec00b90910892178c005860f0db20d2c82b80510395002e004803b00a600ac00b909122e211242f185a50732002c36c802f0bfe0d2c82b8a6501960724316865b034e008c042813508ca407c270400b8076014c00b804300564244224801b00be1dbc005401b801200ec00b9091005616941cc8053008611242f180b30102006c8798347010e017484e82a501a20146175805080bb01740014087868e0e64189861316be023c84e833d0d6609c4043408180a602cc004803b002e424401585a50732010c18981a90c260cfc1a4816f019a) (ReplayFast.packedGroup 6 0x3adc024843915e2477476d8457100a200c4d587810bbe033c121809903fe3b7c02282a51d9605e48b580071142288c9354031800200cc018403b95e23b6a018c031009210e48ee919d24d6115c08c811b03e6200c3c085df04860fdc04c82bd115e1e7c29c817e8067057409c850b019a05bc1fb8b58805f3d4c0018f54805b353c7de401d886a0072007c56f001d00ae32280030c8500a621c84351d59009e9a8845280431654976400f801e116200fc3ef24e206c200ec4391ebd006e02c82e0802b3b74002c015000a3b8200ac50f26423d4c00d93210029006e60d801d0001005658d8e8c8017070478c40059dd2000400d803f000a02d40109098800b006c01f8adb003600140058ee7086a00a424d80690a3e116440187ff10161ef440289ab04623bdc225801f00ae05dc2a484072011001600d850b000a02d400a9098800b3b9c2b5800b00360fe421a922f1016200c3de87ff0046001400fc029046e09b40f891c309823652005c01b07f2016401f8ee7003e002c880802195b6005605a803f00d20052005c03f15b610d403484591016212c1fc8ef30b6e019c1df800b2632077200fc3f900b200fc2b580270041005600f8014804f15ac1fc84351de648bc40588030f7a1ffc011823703d608a41fc8ef3005209b40f891c3097615940059040803702e400d8000804748749b188e2804302d48808c0b003f13348d2840b161d00761fd8bf080370fdc5f8400b80b20ff47be84ab094a002c24584bb1502470c0cc90a680170ff4224820f161e27c4208800b0332009a00cc42b251e3fcc6c5401180223b9a007c80b1006212c3ff800e80230044001801a8023004439180031dd610b408786ff00320002008c723000615ec008401b886a15bc000801b1dd500462b7872300223baa00dc4590027112c02f86ff086a15bc4018013231a1ffc11b85b711c615341fa4019984602c41fd8e2680231bfc7229353120a00443e54015816a302a009c44b00be15bc22086ff1016200c8c6884b0ffe16dc5a083f5080e076a008c71f0e320afc3278692801f11041f94009801e3f4a002c5ed16f5000e000800320520042001c0090846024c0028003016a0072004c5e3001211248b88003085a2bd474184fb09f249843074011802a000c008811d0126006c0598021001245c42f180190026213406282130b4a063c1d54013889210b42f193b72122004c0174015800600442168167002a000c008811d0012006401086a722e2178c10980c5139a09d200ac0090006004408e801b0032024c059842d0a16178c2f68313276e424400a40198006004408e8021001245c437480188037000c008811d004210b4004917121764a4c2d280198dae084a008c0090006004400c9171003618d4143818f016e1694019401b8012000c00880190892178c1d58acf0172004e00d85e300320eac9db85a5159e45c4585801316420834079401b8ede23c4175900112d9006621684490bc618dc1f590bb14ca3c542d283a9040a004a008c0031e2a001400186a7085a00248b884490bc600640088af501263de405a8d1f111e22947a28ecb134a05ec4e740118006001400c801b002100765908f79130a223a00dc0090d4e10b48b885a516162c8409a8f79016a223c46588a9134a0cc444b4019800a000c285800922e2178c2f68313276e1bbc2d280b916162c8400ac1a9003a232c454802d0386227c33582cf052d0016001842d000a42ea008c0090006178c9db842d2176063c8b884490c1e010c57a80930022008c05981cd11e2465c0774013a2e20b8c58590a91641001600485a5085a45c422485e325261b5c57a8b0b24c2246c01090de8007001481480090076000c0f780050af603240098051003200541038339075a2edc1b980ae8033002401d8003002601440f780c90af600142248489002a081c027837700ad00560f781cb258243642b68939067a0d249758155213a3402009c00507f6002401d800303de03242bd8005002a006400d820708920164026917124de3df401580128037002410380590892020c03f926f1efa006c234801f007a180c09a9100807b016400485e30332440200fc6090c4a00f200dc00922e2007c312801b007b002422480b500ae09fc04f835325360d5a00cc44900760054001800500b203b4004803d089245c42f183fb24de129400f92530c421b6418192eb0d6900560048003000a166c224801904120052009c609002618940e78fa6809f00242248059214e08241039171010649bc7be8091095e007c3128056809b0024002803d0076000c2cd81ef22e211242b680a30396074432986eb0d1e0054044801f06a6027c4c4402b8dd61b6497440138c12188405f4003800a40a40049171000a1694009806b0076424422485e30af6000c1cc802b040e070c10481bd0ede0eb41b9837914ca17fc1ac85a500b200f42f183fb1efa129493086b516ea24a406d80e1279100ae224800300320ddc1ba803b072e0024002803d00b20fec02b808a80330024002803d002f01641fd820f2245000e004803b002642442bd800500b200f400b8207038606f494380190056039c0498021016a4a2445488c70e6e000a015c6d906060d4a00cc009040208242248014802f002401d801322e200142d2806b001200f4224805907f641ac1078f7d0116)) (q (ReplayFast.packedGroup 6 0x1c01f800d003e001c0068019001202d2006c0111dd100267728eeb0012001c147807d003a0032008cee51dd60024008801d051e003692b88031dce003474f401380b20fe483340118bda001c03e80090c7e001c03e85ed0029002681480079cca001c0088ee0800f0004008800704c600242f681fb002602cc1fb8bf1170618fc015821111e214fc107872303522ca4053905515da27b41758b47178a2fcc5ee86652476034c42d8be92146122c15692a517ea0c4c2c08d9a80270044003826300990026000800900263a32004c0090026008441b80130086004c0168011000e098c05980031cf208fc12d8025172d0026009800922d20082004c013005a00247378e8b000639cc0018011000e00bc40287af004a00ca004c009004100ce09b90231cf500be22c9257087239fa016c0131d1a000c0088007005a0082012c2251ccd00860088e6a80270044003802100262c6c7574013802645a4010801307ee00440038263042207ec142402180260044003802504c602e48d5802f0042012c002402f80be112c1318fb5150a18fc39d402d84c60112012c011000e098c00980030089007e1fb921d094a4414215805f0896024c00f83d280433e2c009c0111e3e004400980030059004e0088f1f0022000c79080210022001c11e843700be112c78e81fb2322202c00987bd10963c8c137826d263207f41c382270b6e1bf47878ef307ea1b9425e93408043000c2258011000e098c9a280b926cd0046010802504760042010c021006d004601280110042098c2878e78804300d4010857d00220084017803304c6143c01a80468067008401782630022143c0e080331d52070401d8040805f008413180110a1e00cc017404780524952020c035094e36e42ca81fb008e20e201bc0111d1900ce73284370022008476b82630a1e4d3c75740119cca000402a80410a1600841318035000617b41d9843723221bcc8e28805101619b4425801100660c4c377825b016608f42f081fd26321fec5de857f08be1a7c0cb4033802200848c8880b10961ef421b86f31dae098c1118032802300848c8880b109600d421b91c508e21bcc2c78041085a098c001844b00be0044377820b25d614ac98c80b90b6e46ac43683f5228e154416c401180be112c01091911016212c4028035086e4714238804104c6000c1d98037044e178498c87fb0b6e139c1fa9175094e190c008404180420104028804100423b5c7558021086e00d48e2847308e246444028ed7009e01041d98e9b00a64bc40cf8e9c80a7008476b804101563a82027c041009e015c029802080af008476b821a8083010402ac0031dd501067728021006a10dc8e284730de6163c13180551d6e000c05c804080a7000c1138f168083017c2258fb5235601048e58a851829014601a80030afa3ac2027c0031dd600de010843723221bcc40587bd109600ce11e93232631009673280219dba00940108007006600040018037009e3b9c7758eed0026155a027c00308f63b6c01ec5db1dd500de0008003006d00ce00380331dd200d402e4033804a0084003805100020efc01e804f00663ba2027c05f089e09449d2931f11c603c49a2818925fe0a841ce907f0b06421c32793aa807b3ba45968ede807711342238f5c804b3a7c0128029000e00d492a8ee90006353c7754025809e00840038035004a3abc001842d01ba070475491c508e248fc029827504ba44ca012c04f004207046a780250872480417440259e56000c01d4021800e00f402b8003004a016c1478ee9006a008202ed34b1dcd016e00180351e624d2c797402580063ba40008ee508a2094401a93450b6e40e492a8595209e1fc420292ed03e2210c2b885f11dda00941b54057807a000c774804f800e00d49c18e9e807b00f40038ee51dd6000421b8093006a0ecc02f844b00aa013c1478455100a200c3f583c5219a163c2f08f9722d63b1476a80412626030413489e30b5e093425583f4809f01542258437006a0ecc9a284a7128616dc2d785e123224aac402880b238a163c8b5884b08e6073402780411d6901562ed8eda807b00f477540338f623baa00fc033003d001e0038e6480a301447744007800e3b8201bc42d0896024c27b81b3006e17942ba84a7123648fc1b0402d805a3d32029c5752469001e00380008077070479440078076001c77280530896024c7748adb07ee1b8c24285230b46438a029cee5106e01463d48eda807700040038ee51d3e0fdc594803a809f112c0c4850311c6159c11b925c809b01141fb8f8b1de6000c05c91ab0c4a0052024c5a924a5011605c83f726d1001e76e80071cc9010e0018e8e801b1e04122800d2259001e7708007007a000402183f7243a126c7798f8b009205dc1478ee724ae236c01840438c26142c0268ee907ee48742558ef31f16112c049804507ee3bcc43388e30492010a026c3f7243a12947c5844b012610dc1478ee9085600cc1e7847121721164870860f100a139c0f140498b6e238c11b93930c2d01160ca82c50b8e161c71c90e0806710ac2d18032808710ac82085870c1500f66a78e9e801310ac0044033a1da097a003ceeb1dc2001c00080331f163b9a019c3f7243a126c12888e302ee1864018c4350ad64a7a003c0071dc100460088fb2800f001c77580031dd1001e0588e9f0062) (q (ReplayFast.packedGroup 4 0x2e007800680133ba4003800d1c120064014806f1dba002400c800d000e38240058207002201a401483b3004e3b92004c019001a001c704800b040e00a499d8eb720d60022008c029000e070499d8f2720d63b12005c00d2222001c704800a801b00147704009800e01f40e08ea9087245bc2ef800700fa0704754843900123c44117903680173b6c74f8039185100260e080070012081c002933b1d8205ac9d14009801600160048003000e004400980010032003400a80170892282c2e083f91dce10d4002922e802b001c814828e800b200c3ff8015000900660fa8006802f004476e4015a37a008a009ce9f0012000c7748007000240a4006828f0022417c76e40118012000c774800d0002001c03e902900520044103828f08b220144d580148023001c00090290022003414780090036129403e8029007e470c00b8013097611642c78b0f100a103c20889ab002a012438a83030d6a1adc039401583a63b6a006c00d1dc9004600383fd0022081c004800d1dca0004814801b238641ac260828f0bba05d464f40118012000c774800d1dbe0024772800700060004814827b003641bc24d840f051e1b0c76d8ee70022165c03d883b10823b2c3ff9033006204940bb81591fd21772008cedb00da2cf2006cb35000d00260038b350002) (ReplayFast.packedGroup 2 0xa000c0048007086e00041fd8ef30b6e052a004c007056a000e74f8003000b01540044003812e001405a8007000a00041fd80970012000c122825b17690016003800d08720024002820700023b8481483fb20d63b9c75b824500163bb423d8ee500d24812006cedb0012001477080030079)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34640 : (runProg 6 (evenMask 217) (s34640,get4 s34640 0) p34640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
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
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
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
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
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
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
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
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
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
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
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
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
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
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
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
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h16 h21 h36 h38 h52 h56 h70 h80 h85 h86 h104 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6041 u6 6) u16 16) u70 70) u80 80)
  have u89 := (R (R (R (R Z6042 u6 6) u16 16) u70 70) u80 80)
  have u59 := (R (R (R (R Z6043 u6 6) u16 16) u70 70) u80 80)
  have u123 := (R (R (R (R Z6044 u6 6) u16 16) u70 70) u80 80)
  have u40 := (R (R (R (R (R Z6938 u6 6) u16 16) u70 70) u80 80) u104 104)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s34640 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1018,Z4404,Z1018,Z1018⟩,⟨(R u37 Z1878 37),(R Z4875 u8 8),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2791,(R Z5758 u36 36),Z2791,Z2791⟩⟩,⟨⟨Z185,Z3886,Z185,Z185⟩,⟨Z1245,(R Z4538 u56 56),Z1245,Z1245⟩,⟨Z2150,Z5125,Z2150,Z2150⟩,⟨(R u121 Z2980 121),Z6748,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4110,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1476,Z4664,Z1476,Z1476⟩,⟨(R u101 Z2316 101),(R (R Z5317 u36 36) u86 86),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3232 u59 59),(R (R Z6971 u6 6) u70 70),(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩,⟨⟨(R Z749 u16 16),Z4258,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1596 91),(R Z4787 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2493 57),(R Z5475 u86 86),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3382,Z7242,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3742,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4436,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1901 101),(R (R Z4899 u8 8) u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2837,(R Z5782 u36 36),Z2837,Z2837⟩⟩,⟨⟨Z346,(R Z3999 u8 8),Z346,Z346⟩,⟨Z1344,(R Z4570 u36 36),Z1344,Z1344⟩,⟨(R (R Z2195 u44 44) u59 59),(R Z5151 u36 36),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R u57 Z3118 57),(R (R Z6887 u6 6) u70 70),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4144,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1507,Z4698,Z1507,Z1507⟩,⟨Z2358,(R Z5373 u36 36),Z2358,Z2358⟩,⟨(R Z3263 u123 123),(R (R Z6999 u6 6) u70 70),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u65 Z859 65),Z4290,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1647,(R (R Z4804 u8 8) u86 86),Z1647,Z1647⟩,⟨Z2577,(R (R Z5499 u56 56) u86 86),Z2577,Z2577⟩,⟨Z3467,(R (R Z7424 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3814,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1160 21),Z4468,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1972 37),(R Z5078 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2909 u104 104),(R Z5847 u56 56),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4032 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1380 91),Z4600,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2256 108),(R Z5174 u56 56),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3175,(R (R Z6908 u6 6) u70 70),Z3175,Z3175⟩⟩,⟨⟨(R Z644 u5 5),Z4180,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1530,Z4730,Z1530,Z1530⟩,⟨Z2392,Z5410,Z2392,Z2392⟩,⟨Z3295,(R (R Z7036 u6 6) u70 70),Z3295,Z3295⟩⟩,⟨⟨Z923,(R Z4328 u86 86),Z923,Z923⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z4826 u8 8),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2632,(R Z5610 u36 36),Z2632,Z2632⟩,⟨Z3564,(R (R Z7456 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3862,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1200 u85 85),Z4504,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u57 Z2076 57),(R Z5096 u86 86),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2948 57),(R (R Z6713 u6 6) u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z492,Z4072,Z492,Z492⟩,⟨(R u27 Z1404 27),(R Z4634 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2272 108),Z5192,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3197,(R (R (R (R Z6936 u6 6) u16 16) u70 70) u80 80),Z3197,Z3197⟩⟩,⟨⟨Z690,Z4226,Z690,Z690⟩,⟨(R u27 Z1558 27),(R Z4762 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2431,(R Z5451 u86 86),Z2431,Z2431⟩,⟨Z3311,(R (R Z7173 u16 16) u80 80),Z3311,Z3311⟩⟩,⟨⟨(R u91 Z970 91),(R Z4364 u86 86),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1797,(R (R Z4855 u8 8) u56 56),Z1797,Z1797⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z5702 u56 56),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3615,Z7735,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3692,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1029,Z4412,Z1029,Z1029⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z4883 u8 8),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2801 u86 86),(R Z5769 u36 36),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z189,(R Z3976 u8 8),Z189,Z189⟩,⟨(R Z1249 u86 86),Z4546,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u108 Z2156 108),Z5132,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z3052,(R (R Z6782 u16 16) u80 80),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z548 91),Z4118,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1494 u85 85) u89 89),Z4672,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2325,(R Z5322 u86 86),Z2325,Z2325⟩,⟨Z3239,(R (R Z6977 u6 6) u70 70),Z3239,Z3239⟩⟩,⟨⟨Z765,Z4266,Z765,Z765⟩,⟨Z1621,(R Z4792 u8 8),Z1621,Z1621⟩,⟨(R u121 Z2529 121),(R Z5480 u86 86),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3418,(R (R Z7296 u16 16) u80 80),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3750,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1099 21),Z4444,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1936 101),(R Z4903 u8 8),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2849,(R Z5786 u36 36),Z2849,Z2849⟩⟩,⟨⟨Z350,(R Z4006 u8 8),Z350,Z350⟩,⟨Z1352,(R Z4578 u36 36),Z1352,Z1352⟩,⟨(R u108 Z2203 108),(R Z5155 u36 36),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3138 121),(R (R Z6892 u6 6) u70 70),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z593,(R Z4152 u36 36),Z593,Z593⟩,⟨Z1511,Z4706,Z1511,Z1511⟩,⟨Z2374,(R (R Z5378 u36 36) u56 56),Z2374,Z2374⟩,⟨Z3268,(R (R Z7006 u6 6) u70 70),Z3268,Z3268⟩⟩,⟨⟨Z883,(R Z4300 u56 56),Z883,Z883⟩,⟨(R Z1655 u80 80),(R (R Z4808 u8 8) u86 86),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2587,(R Z5506 u86 86),Z2587,Z2587⟩,⟨Z3496,(R (R Z7434 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1180,(R Z4476 u36 36),Z1180,Z1180⟩,⟨(R u101 Z1996 101),Z5083,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2917 57),Z5851,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4040 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1390 91),(R Z4608 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2260 108),Z5178,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3181,(R (R Z6916 u6 6) u70 70),Z3181,Z3181⟩⟩,⟨⟨Z654,Z4188,Z654,Z654⟩,⟨Z1538,(R (R Z4747 u8 8) u56 56),Z1538,Z1538⟩,⟨Z2404,(R Z5414 u56 56),Z2404,Z2404⟩,⟨Z3299,(R (R Z7070 u16 16) u80 80),Z3299,Z3299⟩⟩,⟨⟨(R Z930 u86 86),(R Z4336 u86 86),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1750,(R (R Z4834 u8 8) u56 56),Z1750,Z1750⟩,⟨(R (R Z2644 u116 116) u123 123),Z5656,(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩,⟨Z3572,(R (R Z7478 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3868,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1206,(R Z4514 u36 36),Z1206,Z1206⟩,⟨(R u121 Z2102 121),(R Z5100 u86 86),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2952 57),(R (R Z6719 u6 6) u70 70),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z499,(R Z4084 u36 36),Z499,Z499⟩,⟨(R u91 Z1424 91),Z4642,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2278 37),(R Z5214 u86 86),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3201,(R (R (R (R Z6943 u6 6) u16 16) u70 70) u80 80),Z3201,Z3201⟩⟩,⟨⟨Z707,Z4234,Z707,Z707⟩,⟨(R u27 Z1565 27),(R Z4766 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2435,(R Z5461 u86 86),Z2435,Z2435⟩,⟨Z3315,(R (R Z7191 u16 16) u80 80),Z3315,Z3315⟩⟩,⟨⟨(R u91 Z979 91),Z4378,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1801,(R (R Z4859 u8 8) u36 36),Z1801,Z1801⟩,⟨(R u101 Z2738 101),Z5735,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3632,Z7789,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1038 u116 116),Z4420,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1892 101),(R Z4888 u8 8),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2805 u86 86),(R Z5773 u36 36),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z193,(R Z3984 u8 8),Z193,Z193⟩,⟨(R Z1253 u86 86),(R Z4554 u36 36),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨Z2160,Z5136,Z2160,Z2160⟩,⟨(R u108 Z3097 108),Z6795,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u91 Z557 91),Z4128,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1499 u85 85) u89 89),(R Z4680 u56 56),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2341,Z5341,Z2341,Z2341⟩,⟨Z3247,(R (R Z6983 u6 6) u70 70),Z3247,Z3247⟩⟩,⟨⟨(R Z771 u80 80),(R Z4274 u36 36),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1630 u16 16),(R Z4796 u8 8),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u52 Z2544 52),(R Z5487 u86 86),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3437,Z7348,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1108,Z4452,Z1108,Z1108⟩,⟨Z1958,(R Z5020 u36 36),Z1958,Z1958⟩,⟨Z2856,(R Z5803 u56 56),Z2856,Z2856⟩⟩,⟨⟨(R (R (R Z401 u70 70) u80 80) u104 104),(R (R Z4012 u8 8) u36 36),(R (R (R Z401 u70 70) u80 80) u104 104),(R (R (R Z401 u70 70) u80 80) u104 104)⟩,⟨(R Z1356 u89 89),(R Z4586 u36 36),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2214,(R Z5161 u56 56),Z2214,Z2214⟩,⟨(R u121 Z3149 121),(R (R Z6899 u6 6) u70 70),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4162,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1515,(R Z4714 u56 56),Z1515,Z1515⟩,⟨Z2379,Z5383,Z2379,Z2379⟩,⟨Z3276,(R (R Z7024 u6 6) u70 70),Z3276,Z3276⟩⟩,⟨⟨Z898,Z4308,Z898,Z898⟩,⟨Z1659,(R (R Z4812 u8 8) u86 86),Z1659,Z1659⟩,⟨(R Z2591 u116 116),(R (R Z5547 u36 36) u56 56),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3524,(R (R Z7442 u16 16) u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3835,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1184,Z4486,Z1184,Z1184⟩,⟨(R u101 Z2000 101),Z5087,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2932 121),Z5855,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z472,(R Z4048 u8 8),Z472,Z472⟩,⟨(R u27 Z1396 27),Z4616,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2264 108),(R Z5183 u56 56),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3186,(R (R Z6922 u6 6) u70 70),Z3186,Z3186⟩⟩,⟨⟨Z666,Z4202,Z666,Z666⟩,⟨(R Z1547 u86 86),(R Z4754 u8 8),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2415,(R Z5431 u86 86),Z2415,Z2415⟩,⟨Z3303,(R (R Z7077 u16 16) u80 80),Z3303,Z3303⟩⟩,⟨⟨(R Z934 u86 86),(R Z4348 u86 86),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1760,(R Z4840 u8 8),Z1760,Z1760⟩,⟨(R u52 Z2651 52),(R (R Z5668 u36 36) u56 56),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3579,Z7506,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z172,Z3876,Z172,Z172⟩,⟨(R (R Z1227 u8 8) u56 56),Z4522,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2117,(R Z5111 u56 56),Z2117,Z2117⟩,⟨(R u57 Z2956 57),(R (R Z6726 u6 6) u70 70),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z507,Z4094,Z507,Z507⟩,⟨(R u91 Z1428 91),Z4650,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2291 37),(R Z5221 u86 86),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3205,(R (R Z6948 u6 6) u70 70),Z3205,Z3205⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4242,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u27 Z1572 27),(R (R Z4774 u8 8) u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u40 Z2449 40),(R (R Z5467 u36 36) u86 86),(R u40 Z2449 40),(R u40 Z2449 40)⟩,⟨Z3333,(R (R Z7199 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z989,Z4386,Z989,Z989⟩,⟨Z1814,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1814,Z1814⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z5748 u56 56),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3718,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1044 21),Z4428,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1896 101),(R (R Z4894 u8 8) u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2829 u56 56),(R Z5777 u36 36),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z3992 u8 8) u86 86),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1324,(R Z4562 u36 36),Z1324,Z1324⟩,⟨Z2168,Z5146,Z2168,Z2168⟩,⟨(R u57 Z3110 57),Z6869,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z567,Z4136,Z567,Z567⟩,⟨Z1503,Z4688,Z1503,Z1503⟩,⟨(R Z2350 u38 38),Z5366,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3258 u123 123),(R (R Z6992 u6 6) u70 70),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R Z775 u80 80),Z4282,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1636,(R (R Z4800 u8 8) u86 86),Z1636,Z1636⟩,⟨(R u52 Z2557 52),(R Z5493 u86 86),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3456,(R (R Z7401 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1150 21),Z4460,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u40 (R u37 Z1962 37) 40),Z5072,(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,⟨Z2894,(R Z5828 u56 56),Z2894,Z2894⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u104 104),(R Z4022 u8 8),(R (R (R Z405 u70 70) u80 80) u104 104),(R (R (R Z405 u70 70) u80 80) u104 104)⟩,⟨(R u27 Z1365 27),Z4592,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2252 108),(R Z5168 u56 56),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3161,(R (R Z6903 u6 6) u70 70),Z3161,Z3161⟩⟩,⟨⟨Z618,Z4170,Z618,Z618⟩,⟨Z1519,Z4722,Z1519,Z1519⟩,⟨Z2383,(R Z5399 u56 56),Z2383,Z2383⟩,⟨(R Z3290 u56 56),(R (R Z7029 u6 6) u70 70),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z908,(R Z4318 u86 86),Z908,Z908⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4822 u8 8) u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2597 52),Z5587,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3546,(R (R Z7448 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1196 u85 85),Z4494,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R Z5091 u86 86),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56)⟩,⟨(R u121 Z2942 121),(R Z5865 u56 56),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z484,Z4060,Z484,Z484⟩,⟨(R u27 Z1400 27),Z4624,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2268 108),(R Z5188 u56 56),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3193,(R (R Z6931 u6 6) u70 70),Z3193,Z3193⟩⟩,⟨⟨Z671,(R Z4216 u36 36),Z671,Z671⟩,⟨(R Z1551 u86 86),(R (R Z4758 u8 8) u36 36),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2424,(R Z5443 u86 86),Z2424,Z2424⟩,⟨Z3307,Z7092,Z3307,Z3307⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4356 u56 56) u86 86),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1765,(R Z4846 u8 8),Z1765,Z1765⟩,⟨(R (R u52 (R Z2673 u36 36) 52) u56 56),Z5693,(R (R u52 (R Z2673 u36 36) 52) u56 56),(R (R u52 (R Z2673 u36 36) 52) u56 56)⟩,⟨Z3595,Z7522,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z181,Z3881,Z181,Z181⟩,⟨Z1235,Z4530,Z1235,Z1235⟩,⟨(R Z2143 u44 44),Z5115,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2976 121),(R (R Z6733 u16 16) u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z511,Z4102,Z511,Z511⟩,⟨Z1447,(R Z4658 u56 56),Z1447,Z1447⟩,⟨(R u101 Z2307 101),(R Z5308 u56 56),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3209,(R (R Z6954 u6 6) u70 70),Z3209,Z3209⟩⟩,⟨⟨Z735,Z4250,Z735,Z735⟩,⟨(R u91 Z1586 91),(R Z4782 u8 8),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 Z2473 108),(R (R Z5471 u36 36) u86 86),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3351,Z7209,Z3351,Z3351⟩⟩,⟨⟨(R u52 Z1005 52),Z4396,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1848,(R Z4869 u8 8),Z1848,Z1848⟩,⟨Z2780,Z5752,Z2780,Z2780⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1021,(R Z4406 u56 56),Z1021,Z1021⟩,⟨(R u37 Z1879 37),(R Z4876 u8 8),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2793,(R Z5759 u36 36),Z2793,Z2793⟩⟩,⟨⟨Z186,Z3891,Z186,Z186⟩,⟨Z1246,(R Z4540 u56 56),Z1246,Z1246⟩,⟨Z2152,Z5127,Z2152,Z2152⟩,⟨(R u121 Z2981 121),(R (R Z6749 u16 16) u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4112,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1477,Z4666,Z1477,Z1477⟩,⟨(R u101 Z2317 101),(R Z5318 u86 86),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3233 u59 59),(R (R Z6972 u6 6) u70 70),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z761,Z4260,Z761,Z761⟩,⟨(R u91 Z1597 91),(R (R Z4789 u8 8) u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2516 121),(R (R Z5477 u56 56) u86 86),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3385,Z7259,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3743,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4438,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1902 101),(R (R Z4900 u8 8) u56 56),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2838,(R (R Z5783 u36 36) u56 56),Z2838,Z2838⟩⟩,⟨⟨Z347,(R Z4000 u8 8),Z347,Z347⟩,⟨Z1347,(R Z4572 u36 36),Z1347,Z1347⟩,⟨(R u108 Z2197 108),(R Z5152 u36 36),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3132 121),(R (R Z6889 u6 6) u70 70),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4146,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1508,Z4700,Z1508,Z1508⟩,⟨Z2367,(R Z5375 u36 36),Z2367,Z2367⟩,⟨Z3264,(R (R Z7000 u6 6) u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z866 65),Z4292,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1650,(R (R Z4805 u8 8) u86 86),Z1650,Z1650⟩,⟨Z2584,(R (R Z5503 u56 56) u86 86),Z2584,Z2584⟩,⟨Z3488,(R (R Z7428 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1162 21),Z4470,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1973 37),Z5079,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z5848 u56 56),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4034 u8 8) u56 56),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1381 91),Z4602,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2257 108),Z5175,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3178,(R (R Z6911 u6 6) u70 70),Z3178,Z3178⟩⟩,⟨⟨Z645,Z4182,Z645,Z645⟩,⟨Z1532,Z4732,Z1532,Z1532⟩,⟨Z2395,Z5411,Z2395,Z2395⟩,⟨Z3296,(R (R Z7038 u16 16) u80 80),Z3296,Z3296⟩⟩,⟨⟨Z924,(R (R Z4330 u36 36) u86 86),Z924,Z924⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z4827 u8 8),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2639,(R Z5616 u36 36),Z2639,Z2639⟩,⟨Z3566,(R (R Z7474 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1201,Z4506,Z1201,Z1201⟩,⟨(R u121 Z2093 121),(R Z5097 u86 86),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2949 57),(R (R Z6714 u6 6) u70 70),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z495,Z4078,Z495,Z495⟩,⟨(R u91 Z1421 91),(R Z4636 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2274 108),(R Z5193 u86 86),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3198,(R (R (R (R Z6937 u6 6) u16 16) u70 70) u80 80),Z3198,Z3198⟩⟩,⟨⟨(R (R Z695 u6 6) u16 16),Z4228,(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨(R u27 Z1559 27),(R Z4763 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2432,(R Z5452 u86 86),Z2432,Z2432⟩,⟨Z3312,Z7182,Z3312,Z3312⟩⟩,⟨⟨(R u91 Z971 91),(R Z4366 u86 86),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1798,(R Z4856 u8 8),Z1798,Z1798⟩,⟨(R u101 Z2729 101),(R Z5703 u56 56),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3616,Z7756,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3694,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1032,Z4414,Z1032,Z1032⟩,⟨(R u101 Z1889 101),(R (R Z4885 u8 8) u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2802 u86 86),(R (R Z5770 u36 36) u56 56),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z190,(R Z3978 u8 8),Z190,Z190⟩,⟨(R Z1250 u86 86),Z4548,(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R u108 Z2157 108),Z5133,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R (R Z3075 u44 44) u59 59),(R (R Z6788 u16 16) u80 80),(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨(R u91 Z550 91),Z4120,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1495 u85 85) u89 89),Z4674,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2329,(R (R Z5323 u56 56) u86 86),Z2329,Z2329⟩,⟨Z3240,(R (R Z6979 u6 6) u70 70),Z3240,Z3240⟩⟩,⟨⟨Z766,Z4268,Z766,Z766⟩,⟨(R Z1627 u16 16),(R Z4793 u8 8),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u121 Z2532 121),(R Z5481 u86 86),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3432,(R (R Z7302 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3752,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1100 21),Z4446,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1937 101),(R Z4948 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2850,(R Z5787 u36 36),Z2850,Z2850⟩⟩,⟨⟨Z352,(R Z4008 u8 8),Z352,Z352⟩,⟨Z1353,(R Z4580 u36 36),Z1353,Z1353⟩,⟨(R u108 Z2205 108),(R Z5156 u36 36),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3142 121),(R (R Z6895 u6 6) u70 70),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4154,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1512,Z4708,Z1512,Z1512⟩,⟨Z2376,(R Z5379 u36 36),Z2376,Z2376⟩,⟨Z3270,(R (R Z7007 u6 6) u70 70),Z3270,Z3270⟩⟩,⟨⟨Z894,Z4302,Z894,Z894⟩,⟨(R Z1656 u80 80),(R (R (R Z4809 u8 8) u56 56) u86 86),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2588 u116 116),(R Z5507 u86 86),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3512,(R (R Z7438 u16 16) u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3824,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1181,Z4478,Z1181,Z1181⟩,⟨(R u101 Z1997 101),(R Z5084 u56 56),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2924 57),Z5852,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z455 u89 89),(R Z4042 u8 8),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4610,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2261 108),(R Z5179 u56 56),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3182,(R (R (R (R Z6917 u6 6) u16 16) u70 70) u80 80),Z3182,Z3182⟩⟩,⟨⟨Z656,Z4190,Z656,Z656⟩,⟨Z1539,(R Z4751 u8 8),Z1539,Z1539⟩,⟨Z2406,Z5415,Z2406,Z2406⟩,⟨Z3300,(R (R Z7071 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨(R Z931 u86 86),(R Z4340 u86 86),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1752,(R Z4836 u8 8),Z1752,Z1752⟩,⟨(R (R Z2645 u116 116) u123 123),Z5657,(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩,⟨Z3574,(R (R Z7480 u16 16) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3873,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1212,(R Z4516 u36 36),Z1212,Z1212⟩,⟨(R u121 Z2106 121),(R Z5101 u86 86),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2953 57),(R (R Z6721 u6 6) u70 70),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z501,Z4088,Z501,Z501⟩,⟨(R u91 Z1425 91),Z4644,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2281 37),(R Z5215 u86 86),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3202,(R (R (R (R Z6944 u6 6) u16 16) u70 70) u80 80),Z3202,Z3202⟩⟩,⟨⟨Z716,Z4236,Z716,Z716⟩,⟨(R u27 Z1566 27),(R Z4767 u8 8),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u40 Z2437 40),(R Z5462 u86 86),(R u40 Z2437 40),(R u40 Z2437 40)⟩,⟨Z3316,(R (R Z7192 u16 16) u80 80),Z3316,Z3316⟩⟩,⟨⟨(R u91 Z980 91),Z4380,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1811,(R (R Z4861 u8 8) u36 36),Z1811,Z1811⟩,⟨(R u101 Z2740 101),Z5736,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3633,Z7835,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1039 u116 116),Z4422,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1893 101),(R (R Z4890 u8 8) u56 56),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2806,(R Z5774 u36 36),Z2806,Z2806⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z3986 u8 8),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1307,(R Z4556 u36 36),Z1307,Z1307⟩,⟨Z2161,(R Z5138 u36 36),Z2161,Z2161⟩,⟨(R (R Z3100 u116 116) u123 123),Z6800,(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4130 u86 86),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1500,Z4682,Z1500,Z1500⟩,⟨Z2342,(R Z5348 u56 56),Z2342,Z2342⟩,⟨Z3251,(R (R Z6986 u6 6) u70 70),Z3251,Z3251⟩⟩,⟨⟨(R Z772 u80 80),(R Z4276 u36 36),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1631 u16 16),(R Z4797 u8 8),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u52 Z2552 52),(R Z5488 u86 86),(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3439,Z7383,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1110,(R Z4454 u56 56),Z1110,Z1110⟩,⟨(R u40 (R u37 Z1959 37) 40),(R Z5063 u36 36),(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,⟨Z2858,Z5805,Z2858,Z2858⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),(R Z4014 u8 8),(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨(R Z1357 u89 89),(R Z4587 u36 36),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R Z2222 u123 123),Z5162,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u121 Z3150 121),(R (R Z6900 u6 6) u70 70),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4164,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1516,(R Z4716 u56 56),Z1516,Z1516⟩,⟨Z2380,(R Z5386 u56 56),Z2380,Z2380⟩,⟨Z3277,(R (R Z7025 u6 6) u70 70),Z3277,Z3277⟩⟩,⟨⟨Z901,Z4310,Z901,Z901⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z4814 u8 8),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2592,(R Z5548 u36 36),Z2592,Z2592⟩,⟨Z3525,(R (R Z7443 u16 16) u80 80),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3840,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1193,Z4488,Z1193,Z1193⟩,⟨(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),(R Z5088 u86 86),(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56)⟩,⟨(R u121 Z2933 121),Z5856,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z475,Z4052,Z475,Z475⟩,⟨(R u27 Z1397 27),Z4618,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2265 108),Z5184,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3187,(R (R Z6926 u6 6) u70 70),Z3187,Z3187⟩⟩,⟨⟨Z668,Z4210,Z668,Z668⟩,⟨(R Z1548 u86 86),(R Z4755 u8 8),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2417,(R Z5432 u86 86),Z2417,Z2417⟩,⟨Z3304,(R (R Z7079 u16 16) u80 80),Z3304,Z3304⟩⟩,⟨⟨(R Z935 u86 86),(R Z4350 u86 86),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1761,(R Z4842 u8 8),Z1761,Z1761⟩,⟨(R u52 Z2656 52),(R Z5671 u36 36),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3589,Z7513,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z175,Z3878,Z175,Z175⟩,⟨Z1232,Z4524,Z1232,Z1232⟩,⟨Z2135,Z5112,Z2135,Z2135⟩,⟨(R u121 Z2973 121),(R (R Z6729 u6 6) u70 70),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z508,Z4096,Z508,Z508⟩,⟨(R u91 Z1429 91),Z4652,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2294 37),(R Z5276 u36 36),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3206,(R (R Z6949 u6 6) u70 70),Z3206,Z3206⟩⟩,⟨⟨(R Z722 u70 70),Z4244,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u91 Z1580 91),(R Z4776 u8 8),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z5468 u36 36) u86 86),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3337,Z7203,Z3337,Z3337⟩⟩,⟨⟨(R u52 Z999 52),Z4388,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1815,(R (R Z4865 u8 8) u36 36),Z1815,Z1815⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z5749 u56 56),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1051 21),(R Z4430 u36 36),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1897 101),(R Z4895 u8 8),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2830 u56 56),(R Z5778 u36 36),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z3994 u8 8),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1329 u25 25),(R Z4564 u36 36),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2170,Z5147,Z2170,Z2170⟩,⟨(R u57 Z3111 57),(R (R Z6884 u6 6) u70 70),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z579,Z4138,Z579,Z579⟩,⟨Z1504,Z4690,Z1504,Z1504⟩,⟨(R Z2351 u38 38),(R Z5369 u56 56),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3259 u123 123),(R (R Z6995 u6 6) u70 70),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z776,Z4284,Z776,Z776⟩,⟨Z1641,(R (R Z4801 u8 8) u86 86),Z1641,Z1641⟩,⟨Z2560,(R Z5494 u86 86),Z2560,Z2560⟩,⟨Z3460,(R (R Z7405 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1151 21),Z4462,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1969 37),(R Z5073 u86 86),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2900,(R Z5832 u56 56),Z2900,Z2900⟩⟩,⟨⟨Z406,(R Z4024 u8 8),Z406,Z406⟩,⟨(R u27 Z1372 27),Z4594,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2253 108),Z5171,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3166,(R (R Z6905 u6 6) u70 70),Z3166,Z3166⟩⟩,⟨⟨Z621,(R Z4174 u56 56),Z621,Z621⟩,⟨Z1520,Z4724,Z1520,Z1520⟩,⟨Z2385,Z5401,Z2385,Z2385⟩,⟨Z3291,(R (R Z7030 u6 6) u70 70),Z3291,Z3291⟩⟩,⟨⟨Z911,(R Z4320 u86 86),Z911,Z911⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z4823 u8 8),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2598 52),(R Z5594 u56 56),(R u52 Z2598 52),(R u52 Z2598 52)⟩,⟨Z3547,(R (R Z7450 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3859,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1197 u85 85),(R Z4498 u56 56),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),(R (R Z5092 u36 36) u86 86),(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R Z5869 u56 56),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z486,(R Z4062 u86 86),Z486,Z486⟩,⟨(R u27 Z1401 27),Z4626,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2269 108),(R Z5189 u56 56),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3194,(R (R (R (R Z6932 u6 6) u16 16) u70 70) u80 80),Z3194,Z3194⟩⟩,⟨⟨Z677,Z4220,Z677,Z677⟩,⟨(R Z1552 u86 86),(R Z4759 u8 8),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2427,(R Z5445 u86 86),Z2427,Z2427⟩,⟨Z3308,Z7134,Z3308,Z3308⟩⟩,⟨⟨(R u27 Z954 27),(R Z4358 u86 86),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1786 u36 36),(R Z4847 u8 8),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2700,Z5696,Z2700,Z2700⟩,⟨Z3596,Z7525,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z182,Z3882,Z182,Z182⟩,⟨Z1236,Z4532,Z1236,Z1236⟩,⟨(R u108 Z2144 108),Z5116,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2977 121),Z6734,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z512,Z4104,Z512,Z512⟩,⟨(R u21 Z1455 21),(R Z4659 u56 56),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2310 101),(R Z5314 u86 86),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3210,(R (R Z6956 u6 6) u70 70),Z3210,Z3210⟩⟩,⟨⟨Z739,Z4252,Z739,Z739⟩,⟨(R u91 Z1590 91),(R Z4783 u8 8),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z5472 u36 36) u86 86),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3352,Z7210,Z3352,Z3352⟩⟩,⟨⟨(R u52 Z1008 52),Z4398,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u108 Z1853 108),(R (R Z4872 u8 8) u56 56),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2781,(R Z5754 u36 36),Z2781,Z2781⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1026,(R Z4408 u56 56),Z1026,Z1026⟩,⟨(R u37 Z1880 37),(R Z4880 u8 8),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2796,(R Z5760 u36 36),Z2796,Z2796⟩⟩,⟨⟨Z187,(R Z3915 u86 86),Z187,Z187⟩,⟨Z1247,Z4542,Z1247,Z1247⟩,⟨(R u108 Z2154 108),(R Z5128 u36 36),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2982 121),Z6750,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4114,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1483,Z4668,Z1483,Z1483⟩,⟨(R u101 Z2320 101),(R Z5319 u86 86),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3234 u59 59),(R (R Z6973 u6 6) u70 70),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z763,Z4262,Z763,Z763⟩,⟨(R u91 Z1598 91),(R Z4790 u8 8),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2523 121),(R Z5478 u86 86),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3390,Z7278,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3746,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1096 21),Z4440,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1903 101),(R Z4901 u8 8),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2839,(R (R Z5784 u36 36) u56 56),Z2839,Z2839⟩⟩,⟨⟨Z348,(R Z4002 u8 8),Z348,Z348⟩,⟨Z1350,(R (R Z4574 u36 36) u56 56),Z1350,Z1350⟩,⟨(R u108 Z2198 108),(R (R Z5153 u36 36) u56 56),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3136 121),(R (R Z6890 u6 6) u70 70),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4148,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1509,Z4702,Z1509,Z1509⟩,⟨Z2368,(R Z5376 u36 36),Z2368,Z2368⟩,⟨Z3265,(R (R Z7003 u6 6) u70 70),Z3265,Z3265⟩⟩,⟨⟨(R u65 Z872 65),Z4294,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1653 u80 80),(R (R Z4806 u8 8) u86 86),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2585,(R (R Z5504 u56 56) u86 86),Z2585,Z2585⟩,⟨Z3489,(R (R Z7429 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1164 21),Z4472,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1974 37),Z5081,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z5849 u56 56),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4036 u8 8) u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1387 91),Z4604,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2258 108),Z5176,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3179,(R (R Z6912 u6 6) u70 70),Z3179,Z3179⟩⟩,⟨⟨Z647,Z4184,Z647,Z647⟩,⟨Z1533,(R Z4733 u8 8),Z1533,Z1533⟩,⟨Z2401,(R Z5412 u56 56),Z2401,Z2401⟩,⟨Z3297,(R (R Z7053 u16 16) u80 80),Z3297,Z3297⟩⟩,⟨⟨Z925,(R (R Z4332 u36 36) u86 86),Z925,Z925⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z4828 u8 8) u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2641 u116 116) u123 123),(R Z5634 u56 56),(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩,⟨Z3569,(R (R Z7476 u16 16) u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z139,Z3864,Z139,Z139⟩,⟨Z1202,Z4510,Z1202,Z1202⟩,⟨(R u121 Z2096 121),(R (R Z5098 u56 56) u86 86),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2950 57),(R (R (R (R Z6716 u6 6) u16 16) u70 70) u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z497,Z4080,Z497,Z497⟩,⟨(R u91 Z1422 91),Z4638,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2275 108),(R Z5204 u56 56),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3199,(R (R (R (R Z6940 u6 6) u16 16) u70 70) u80 80),Z3199,Z3199⟩⟩,⟨⟨Z703,Z4230,Z703,Z703⟩,⟨(R u27 Z1560 27),(R (R Z4764 u8 8) u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2433,(R Z5453 u86 86),Z2433,Z2433⟩,⟨Z3313,(R (R Z7188 u16 16) u80 80),Z3313,Z3313⟩⟩,⟨⟨(R u91 Z973 91),(R Z4368 u86 86),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1799,(R Z4857 u8 8),Z1799,Z1799⟩,⟨(R u101 Z2732 101),(R Z5716 u36 36),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3619,Z7784,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3696,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1036,Z4416,Z1036,Z1036⟩,⟨(R u101 Z1890 101),(R Z4886 u8 8),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2803 u86 86),(R Z5771 u36 36),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z191,(R Z3980 u8 8),Z191,Z191⟩,⟨(R Z1251 u86 86),Z4550,(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R u108 Z2158 108),(R Z5134 u56 56),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u108 Z3090 108),(R (R Z6790 u16 16) u80 80),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u91 Z554 91),Z4122,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1496 u89 89),Z4676,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2330,(R Z5326 u86 86),Z2330,Z2330⟩,⟨Z3245,(R (R Z6980 u6 6) u70 70),Z3245,Z3245⟩⟩,⟨⟨Z768,Z4270,Z768,Z768⟩,⟨Z1628,(R Z4794 u8 8),Z1628,Z1628⟩,⟨Z2537,(R Z5482 u86 86),Z2537,Z2537⟩,⟨Z3433,(R (R Z7304 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3754,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1102 21),Z4448,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1939 101),Z4988,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2853,(R Z5788 u36 36),Z2853,Z2853⟩⟩,⟨⟨Z385,(R (R Z4010 u8 8) u36 36),Z385,Z385⟩,⟨(R Z1354 u89 89),(R Z4582 u36 36),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2207,Z5159,Z2207,Z2207⟩,⟨(R u121 Z3143 121),(R (R Z6896 u6 6) u70 70),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4156,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1513,(R Z4710 u56 56),Z1513,Z1513⟩,⟨Z2377,(R Z5380 u36 36),Z2377,Z2377⟩,⟨Z3271,(R (R Z7008 u6 6) u70 70),Z3271,Z3271⟩⟩,⟨⟨Z896,Z4304,Z896,Z896⟩,⟨(R Z1657 u80 80),(R (R Z4810 u8 8) u86 86),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2589 u116 116),(R Z5508 u86 86),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3517,(R (R Z7439 u16 16) u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1182,Z4482,Z1182,Z1182⟩,⟨(R u101 Z1998 101),Z5085,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R Z5853 u56 56),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z459,(R Z4044 u8 8),Z459,Z459⟩,⟨Z1394,Z4612,Z1394,Z1394⟩,⟨(R u108 Z2262 108),Z5180,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3183,(R (R Z6918 u6 6) u70 70),Z3183,Z3183⟩⟩,⟨⟨Z657,Z4192,Z657,Z657⟩,⟨Z1542,(R Z4752 u8 8),Z1542,Z1542⟩,⟨Z2407,Z5417,Z2407,Z2407⟩,⟨Z3301,(R (R Z7072 u16 16) u80 80),Z3301,Z3301⟩⟩,⟨⟨(R Z932 u86 86),(R Z4342 u86 86),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1755,(R Z4838 u8 8),Z1755,Z1755⟩,⟨(R Z2646 u123 123),Z5660,(R Z2646 u123 123),(R Z2646 u123 123)⟩,⟨Z3575,(R (R Z7481 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3874,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4518,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u121 Z2109 121),(R Z5105 u36 36),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2954 57),(R (R Z6722 u6 6) u70 70),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z504,Z4090,Z504,Z504⟩,⟨(R u91 Z1426 91),Z4646,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2284 37),(R (R Z5218 u56 56) u86 86),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3203,(R (R (R (R Z6945 u6 6) u16 16) u70 70) u80 80),Z3203,Z3203⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R Z4238 u56 56),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R u27 Z1570 27),(R Z4768 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2438,(R Z5463 u86 86),Z2438,Z2438⟩,⟨Z3326,(R (R Z7196 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u91 Z982 91),(R Z4382 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1812,(R (R Z4862 u8 8) u36 36),Z1812,Z1812⟩,⟨Z2753,Z5737,Z2753,Z2753⟩,⟨Z3635,Z7841,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1040 u116 116),Z4424,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1894 101),(R Z4891 u8 8),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2824,(R (R Z5775 u36 36) u56 56),Z2824,Z2824⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z3988 u8 8),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1318,(R Z4558 u36 36),Z1318,Z1318⟩,⟨Z2162,Z5141,Z2162,Z2162⟩,⟨Z3105,Z6823,Z3105,Z3105⟩⟩,⟨⟨Z560,(R Z4132 u86 86),Z560,Z560⟩,⟨Z1501,Z4684,Z1501,Z1501⟩,⟨Z2345,(R Z5359 u56 56),Z2345,Z2345⟩,⟨Z3252,(R (R Z6987 u6 6) u70 70),Z3252,Z3252⟩⟩,⟨⟨(R Z773 u80 80),Z4278,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1632 u16 16),(R Z4798 u8 8),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u52 Z2553 52),(R (R Z5490 u56 56) u86 86),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3441,(R (R Z7399 u16 16) u80 80),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1113,(R Z4456 u56 56),Z1113,Z1113⟩,⟨(R u40 (R u37 Z1960 37) 40),Z5065,(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,⟨Z2887,(R Z5811 u56 56),Z2887,Z2887⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u104 104),(R Z4016 u8 8),(R (R (R Z403 u70 70) u80 80) u104 104),(R (R (R Z403 u70 70) u80 80) u104 104)⟩,⟨(R Z1358 u89 89),(R Z4588 u36 36),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u108 Z2250 108),Z5163,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3155,(R (R Z6901 u6 6) u70 70),Z3155,Z3155⟩⟩,⟨⟨(R u108 Z611 108),Z4166,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1517,(R Z4718 u56 56),Z1517,Z1517⟩,⟨Z2381,Z5388,Z2381,Z2381⟩,⟨Z3280,(R (R Z7026 u6 6) u70 70),Z3280,Z3280⟩⟩,⟨⟨Z904,Z4312,Z904,Z904⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z4816 u8 8) u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2593 u116 116),(R Z5550 u36 36),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3539,(R (R Z7444 u16 16) u80 80),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3841,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1194,Z4490,Z1194,Z1194⟩,⟨(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R Z5089 u86 86),(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40)⟩,⟨(R u121 Z2939 121),(R Z5857 u56 56),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z478,Z4056,Z478,Z478⟩,⟨(R u27 Z1398 27),Z4620,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2266 108),Z5185,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3188,(R (R Z6927 u6 6) u70 70),Z3188,Z3188⟩⟩,⟨⟨Z669,Z4212,Z669,Z669⟩,⟨Z1549,(R Z4756 u8 8),Z1549,Z1549⟩,⟨Z2418,(R (R Z5439 u56 56) u86 86),Z2418,Z2418⟩,⟨Z3305,(R (R Z7080 u16 16) u80 80),Z3305,Z3305⟩⟩,⟨⟨Z936,(R Z4352 u86 86),Z936,Z936⟩,⟨Z1762,(R Z4843 u8 8),Z1762,Z1762⟩,⟨(R u52 Z2662 52),(R Z5676 u56 56),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3591,Z7516,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z176,Z3879,Z176,Z176⟩,⟨Z1233,Z4526,Z1233,Z1233⟩,⟨(R Z2138 u44 44),Z5113,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2974 121),(R (R Z6730 u6 6) u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z509,Z4098,Z509,Z509⟩,⟨(R u91 Z1430 91),Z4654,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2296 37),(R Z5303 u56 56),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3207,(R (R Z6950 u6 6) u70 70),Z3207,Z3207⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z4246,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨(R u91 Z1584 91),(R Z4777 u8 8),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2462 108),(R (R (R Z5469 u36 36) u56 56) u86 86),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3339,Z7204,Z3339,Z3339⟩⟩,⟨⟨Z1001,Z4390,Z1001,Z1001⟩,⟨Z1817,(R (R Z4866 u8 8) u36 36),Z1817,Z1817⟩,⟨(R (R Z2777 u38 38) u56 56),Z5750,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4432 u36 36),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1898 101),(R Z4896 u8 8),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2831 u56 56),(R (R Z5779 u36 36) u56 56),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z334,(R Z3996 u8 8),Z334,Z334⟩,⟨(R Z1330 u25 25),(R Z4566 u36 36),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R (R Z2193 u44 44) u59 59),(R Z5148 u36 36),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u57 Z3112 57),(R (R Z6885 u6 6) u70 70),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z586 u16 16),Z4140,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1505,Z4692,Z1505,Z1505⟩,⟨(R Z2353 u38 38),Z5370,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3260 u123 123),(R (R Z6996 u6 6) u70 70),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4286,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1643,(R (R Z4802 u8 8) u86 86),Z1643,Z1643⟩,⟨Z2573,(R Z5496 u86 86),Z2573,Z2573⟩,⟨Z3463,(R (R Z7408 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3811,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1152 21),Z4464,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1970 37),Z5074,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2906 u104 104) u116 116),Z5841,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4026 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4596,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u108 Z2254 108),Z5172,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3172,(R (R Z6906 u6 6) u70 70),Z3172,Z3172⟩⟩,⟨⟨(R Z640 u5 5),(R Z4176 u56 56),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1527,Z4726,Z1527,Z1527⟩,⟨Z2388,(R Z5404 u56 56),Z2388,Z2388⟩,⟨Z3292,(R (R Z7034 u6 6) u70 70),Z3292,Z3292⟩⟩,⟨⟨Z913,(R Z4324 u86 86),Z913,Z913⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z4824 u8 8),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2600 52),Z5596,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3550,(R (R Z7451 u16 16) u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1198 u85 85),(R Z4500 u56 56),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u57 Z2067 57),(R Z5093 u86 86),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2946,(R Z5870 u56 56),Z2946,Z2946⟩⟩,⟨⟨Z488,Z4066,Z488,Z488⟩,⟨(R u27 Z1402 27),Z4628,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2270 108),Z5190,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3195,(R (R (R (R Z6934 u6 6) u16 16) u70 70) u80 80),Z3195,Z3195⟩⟩,⟨⟨Z678,Z4222,Z678,Z678⟩,⟨Z1553,(R Z4760 u8 8),Z1553,Z1553⟩,⟨Z2429,(R Z5448 u86 86),Z2429,Z2429⟩,⟨Z3309,Z7143,Z3309,Z3309⟩⟩,⟨⟨(R u91 Z964 91),(R Z4360 u86 86),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1787 u36 36),(R (R Z4849 u8 8) u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u37 Z2703 37),(R Z5698 u56 56),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3613,Z7556,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z183,Z3883,Z183,Z183⟩,⟨Z1237,Z4534,Z1237,Z1237⟩,⟨(R u108 Z2145 108),(R Z5117 u36 36),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2978 121),Z6742,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4106 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u21 Z1461 21),(R Z4660 u56 56),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z2311 101),(R Z5315 u86 86),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3211,(R (R Z6957 u6 6) u70 70),Z3211,Z3211⟩⟩,⟨⟨Z740,(R Z4254 u86 86),Z740,Z740⟩,⟨(R u91 Z1591 91),(R (R Z4784 u8 8) u86 86),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2488,(R Z5473 u86 86),Z2488,Z2488⟩,⟨Z3353,Z7212,Z3353,Z3353⟩⟩,⟨⟨Z1010,Z4400,Z1010,Z1010⟩,⟨(R u108 Z1859 108),(R Z4873 u8 8),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2784,(R Z5755 u36 36),Z2784,Z2784⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1027,Z4410,Z1027,Z1027⟩,⟨(R u37 Z1885 37),(R Z4882 u8 8),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2800,(R Z5767 u36 36),Z2800,Z2800⟩⟩,⟨⟨Z188,(R Z3974 u8 8),Z188,Z188⟩,⟨(R Z1248 u86 86),Z4544,(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u108 Z2155 108),Z5131,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2998,Z6759,Z2998,Z2998⟩⟩,⟨⟨(R u91 Z546 91),Z4116,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1489,Z4670,Z1489,Z1489⟩,⟨(R u101 Z2322 101),(R Z5321 u86 86),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3237 u59 59),(R (R Z6976 u6 6) u70 70),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z764,Z4264,Z764,Z764⟩,⟨Z1606,(R Z4791 u8 8),Z1606,Z1606⟩,⟨(R u121 Z2525 121),(R Z5479 u86 86),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3417,Z7280,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3747,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1097 21),Z4442,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1904 101),(R Z4902 u8 8),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2841,(R (R Z5785 u36 36) u56 56),Z2841,Z2841⟩⟩,⟨⟨Z349,(R Z4004 u8 8),Z349,Z349⟩,⟨Z1351,(R (R Z4576 u36 36) u56 56),Z1351,Z1351⟩,⟨(R u108 Z2201 108),(R Z5154 u36 36),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3137 121),(R (R Z6891 u6 6) u70 70),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4150 u36 36),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1510,Z4704,Z1510,Z1510⟩,⟨Z2371,(R Z5377 u36 36),Z2371,Z2371⟩,⟨Z3267,(R (R Z7004 u6 6) u70 70),Z3267,Z3267⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R Z4298 u56 56),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1654,(R (R Z4807 u8 8) u86 86),Z1654,Z1654⟩,⟨Z2586,(R (R Z5505 u56 56) u86 86),Z2586,Z2586⟩,⟨Z3495,(R (R Z7433 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3818,Z88,Z88⟩,⟨Z1173,(R Z4474 u36 36),Z1173,Z1173⟩,⟨(R u101 Z1995 101),Z5082,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2915 57),Z5850,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4038 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1388 91),(R Z4606 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2259 108),Z5177,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3180,(R (R Z6915 u6 6) u70 70),Z3180,Z3180⟩⟩,⟨⟨Z648,Z4186,Z648,Z648⟩,⟨Z1536,(R (R Z4741 u8 8) u36 36),Z1536,Z1536⟩,⟨Z2403,(R Z5413 u56 56),Z2403,Z2403⟩,⟨Z3298,(R (R Z7068 u16 16) u80 80),Z3298,Z3298⟩⟩,⟨⟨Z929,(R Z4334 u86 86),Z929,Z929⟩,⟨(R Z1737 u38 38),(R Z4831 u8 8),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2642 u116 116) u123 123),(R Z5653 u36 36),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩,⟨Z3570,(R (R Z7477 u16 16) u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨Z1203,Z4512,Z1203,Z1203⟩,⟨(R u121 Z2100 121),(R Z5099 u86 86),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2951 57),(R (R Z6717 u6 6) u70 70),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z498,(R Z4082 u36 36),Z498,Z498⟩,⟨(R u91 Z1423 91),Z4640,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2276,(R Z5213 u86 86),Z2276,Z2276⟩,⟨Z3200,(R (R (R (R Z6941 u6 6) u16 16) u70 70) u80 80),Z3200,Z3200⟩⟩,⟨⟨Z704,Z4232,Z704,Z704⟩,⟨(R u27 Z1564 27),(R Z4765 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2434,(R (R Z5460 u56 56) u86 86),Z2434,Z2434⟩,⟨Z3314,(R (R Z7190 u16 16) u80 80),Z3314,Z3314⟩⟩,⟨⟨(R u91 Z977 91),Z4370,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1800,(R Z4858 u8 8),Z1800,Z1800⟩,⟨(R u101 Z2734 101),(R Z5734 u56 56),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3620,Z7785,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1037 u116 116),Z4418,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1891 101),(R Z4887 u8 8),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2804 u86 86),(R Z5772 u36 36),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z192,(R Z3982 u8 8),Z192,Z192⟩,⟨Z1252,Z4552,Z1252,Z1252⟩,⟨(R u108 Z2159 108),Z5135,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u108 Z3094 108),(R (R Z6791 u16 16) u80 80),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u91 Z555 91),Z4126,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1498 u85 85) u89 89),(R Z4678 u56 56),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2335,(R Z5330 u36 36),Z2335,Z2335⟩,⟨Z3246,(R (R Z6982 u6 6) u70 70),Z3246,Z3246⟩⟩,⟨⟨Z770,Z4272,Z770,Z770⟩,⟨(R Z1629 u16 16),(R (R Z4795 u8 8) u56 56),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2541,(R Z5485 u86 86),Z2541,Z2541⟩,⟨Z3434,Z7309,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨(R u21 Z1104 21),Z4450,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z1957 u70 70) u104 104),(R (R Z5017 u36 36) u56 56),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2855,Z5796,Z2855,Z2855⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R (R Z4011 u8 8) u36 36),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R Z1355 u89 89),(R Z4584 u36 36),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2211,Z5160,Z2211,Z2211⟩,⟨(R u121 Z3144 121),(R (R Z6898 u6 6) u70 70),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z605,Z4160,Z605,Z605⟩,⟨Z1514,(R Z4712 u56 56),Z1514,Z1514⟩,⟨Z2378,(R Z5381 u36 36),Z2378,Z2378⟩,⟨Z3274,(R (R Z7022 u6 6) u70 70),Z3274,Z3274⟩⟩,⟨⟨Z897,Z4306,Z897,Z897⟩,⟨(R Z1658 u80 80),(R (R Z4811 u8 8) u86 86),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2590 u116 116),(R Z5528 u56 56),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3519,(R (R Z7441 u16 16) u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3833,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1183,Z4484,Z1183,Z1183⟩,⟨(R u101 Z1999 101),Z5086,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2931 121),Z5854,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z471,(R Z4046 u8 8),Z471,Z471⟩,⟨(R u27 Z1395 27),Z4614,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2263 108),Z5181,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3184,(R (R Z6921 u6 6) u70 70),Z3184,Z3184⟩⟩,⟨⟨Z665,(R Z4196 u86 86),Z665,Z665⟩,⟨Z1545,(R (R Z4753 u8 8) u86 86),Z1545,Z1545⟩,⟨Z2414,(R (R Z5427 u56 56) u86 86),Z2414,Z2414⟩,⟨Z3302,(R (R Z7076 u16 16) u80 80),Z3302,Z3302⟩⟩,⟨⟨Z933,(R Z4346 u86 86),Z933,Z933⟩,⟨Z1759,(R (R Z4839 u8 8) u36 36),Z1759,Z1759⟩,⟨(R u52 Z2649 52),Z5661,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3578,(R (R Z7482 u16 16) u80 80),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3875,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4520,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2112,Z5109,Z2112,Z2112⟩,⟨(R u57 Z2955 57),(R (R Z6725 u6 6) u70 70),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z506,Z4092,Z506,Z506⟩,⟨(R u91 Z1427 91),Z4648,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2285 37),(R Z5219 u86 86),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3204,(R (R Z6947 u6 6) u70 70),Z3204,Z3204⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R Z4240 u56 56),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R u27 Z1571 27),(R (R Z4769 u8 8) u86 86),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u40 Z2443 40),(R (R Z5465 u36 36) u86 86),(R u40 Z2443 40),(R u40 Z2443 40)⟩,⟨Z3331,(R (R Z7197 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z985,(R Z4384 u36 36),Z985,Z985⟩,⟨Z1813,(R (R Z4863 u8 8) u36 36),Z1813,Z1813⟩,⟨Z2771,(R Z5747 u56 56),Z2771,Z2771⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1041 u116 116),Z4426,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1895 101),(R Z4893 u8 8),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2827 u56 56),(R Z5776 u36 36),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z300,(R (R Z3990 u8 8) u86 86),Z300,Z300⟩,⟨Z1319,(R Z4560 u36 36),Z1319,Z1319⟩,⟨Z2163,Z5145,Z2163,Z2163⟩,⟨(R u57 Z3106 57),Z6850,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z565,Z4134,Z565,Z565⟩,⟨Z1502,Z4686,Z1502,Z1502⟩,⟨Z2348,Z5361,Z2348,Z2348⟩,⟨Z3257,(R (R Z6990 u6 6) u70 70),Z3257,Z3257⟩⟩,⟨⟨(R Z774 u80 80),Z4280,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1634,(R (R Z4799 u8 8) u86 86),Z1634,Z1634⟩,⟨(R u52 Z2554 52),(R Z5492 u86 86),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3443,(R (R Z7400 u16 16) u80 80),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3795,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1148,Z4458,Z1148,Z1148⟩,⟨(R u40 (R u37 Z1961 37) 40),Z5066,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,⟨Z2889,(R Z5812 u56 56),Z2889,Z2889⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z4020 u8 8),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u27 Z1363 27),Z4590,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2251 108),Z5165,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3158,(R (R (R (R Z6902 u6 6) u16 16) u70 70) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R Z612 u80 80),Z4168,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1518,(R Z4720 u56 56),Z1518,Z1518⟩,⟨Z2382,(R Z5393 u56 56),Z2382,Z2382⟩,⟨Z3283,(R (R Z7028 u6 6) u70 70),Z3283,Z3283⟩⟩,⟨⟨Z906,(R Z4316 u86 86),Z906,Z906⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4819 u8 8),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2594,(R Z5568 u56 56),Z2594,Z2594⟩,⟨Z3545,(R (R Z7447 u16 16) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1195 u85 85),Z4492,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),(R Z5090 u86 86),(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56)⟩,⟨(R u121 Z2940 121),(R Z5863 u56 56),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z483,Z4058,Z483,Z483⟩,⟨(R u27 Z1399 27),Z4622,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2267 108),(R Z5187 u56 56),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3192,(R (R Z6930 u6 6) u70 70),Z3192,Z3192⟩⟩,⟨⟨Z670,(R Z4214 u36 36),Z670,Z670⟩,⟨(R Z1550 u86 86),(R Z4757 u8 8),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2420,(R Z5441 u86 86),Z2420,Z2420⟩,⟨Z3306,Z7085,Z3306,Z3306⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4354 u56 56) u86 86),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1763,(R Z4844 u8 8),Z1763,Z1763⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),(R Z5689 u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,⟨Z3593,Z7520,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z178,Z3880,Z178,Z178⟩,⟨Z1234,Z4528,Z1234,Z1234⟩,⟨(R Z2140 u44 44),Z5114,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2975 121),Z6731,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z510,Z4100,Z510,Z510⟩,⟨Z1446,Z4656,Z1446,Z1446⟩,⟨(R u101 Z2304 101),(R Z5307 u56 56),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3208,(R (R Z6953 u6 6) u70 70),Z3208,Z3208⟩⟩,⟨⟨Z724,Z4248,Z724,Z724⟩,⟨(R u91 Z1585 91),(R Z4781 u8 8),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2467 108),(R (R Z5470 u36 36) u86 86),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3341,Z7205,Z3341,Z3341⟩⟩,⟨⟨(R u52 Z1002 52),Z4394,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u108 Z1846 108),(R (R Z4867 u8 8) u36 36),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2779 u38 38) u56 56),Z5751,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3724,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4434,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1899 101),(R (R Z4898 u8 8) u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2833,(R Z5780 u36 36),Z2833,Z2833⟩⟩,⟨⟨Z335,(R Z3998 u8 8),Z335,Z335⟩,⟨(R Z1331 u25 25),(R Z4568 u36 36),(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R (R Z2194 u44 44) u59 59),(R Z5150 u36 36),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u57 Z3117 57),(R (R (R (R Z6886 u6 6) u16 16) u70 70) u80 80),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4142,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1506,(R Z4696 u56 56),Z1506,Z1506⟩,⟨(R Z2354 u38 38),Z5372,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3262 u123 123),(R (R Z6998 u6 6) u70 70),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4288,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1645,(R (R (R Z4803 u8 8) u36 36) u86 86),Z1645,Z1645⟩,⟨Z2574,(R Z5497 u86 86),Z2574,Z2574⟩,⟨Z3465,(R (R Z7423 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1158,Z4466,Z1158,Z1158⟩,⟨(R u37 Z1971 37),Z5076,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z5843 u56 56),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4028 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1379 91),Z4598,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2255 108),Z5173,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3174,(R (R Z6907 u6 6) u70 70),Z3174,Z3174⟩⟩,⟨⟨(R Z643 u5 5),Z4178,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1529,Z4728,Z1529,Z1529⟩,⟨Z2389,(R Z5408 u56 56),Z2389,Z2389⟩,⟨Z3294,(R (R Z7035 u6 6) u70 70),Z3294,Z3294⟩⟩,⟨⟨Z918,(R Z4326 u86 86),Z918,Z918⟩,⟨Z1712,(R Z4825 u8 8),Z1712,Z1712⟩,⟨(R u52 Z2604 52),Z5606,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3563,(R (R Z7455 u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1199,Z4502,Z1199,Z1199⟩,⟨(R u57 Z2070 57),(R Z5095 u86 86),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2947 57),(R Z5871 u56 56),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z491,Z4070,Z491,Z491⟩,⟨(R u27 Z1403 27),Z4630,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2271 108),Z5191,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3196,(R (R (R (R Z6935 u6 6) u16 16) u70 70) u80 80),Z3196,Z3196⟩⟩,⟨⟨Z681,Z4224,Z681,Z681⟩,⟨(R u27 Z1554 27),(R Z4761 u8 8),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2430,(R (R Z5450 u56 56) u86 86),Z2430,Z2430⟩,⟨Z3310,Z7165,Z3310,Z3310⟩⟩,⟨⟨(R u91 Z967 91),(R Z4362 u86 86),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1788 u36 36),(R Z4852 u8 8),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z5700,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3614,Z7673,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z184,Z3885,Z184,Z184⟩,⟨Z1244,Z4536,Z1244,Z1244⟩,⟨(R u108 Z2147 108),Z5120,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2979 121),Z6746,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4108 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1470 u25 25),Z4662,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u101 Z2313 101),(R Z5316 u86 86),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3219,(R (R Z6958 u6 6) u70 70),Z3219,Z3219⟩⟩,⟨⟨(R Z747 u16 16),(R Z4256 u86 86),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1592 91),(R Z4785 u8 8),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2490 57),(R Z5474 u86 86),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3359,Z7239,Z3359,Z3359⟩⟩,⟨⟨Z1016,Z4402,Z1016,Z1016⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z4874 u8 8),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2790,(R (R Z5757 u36 36) u56 56),Z2790,Z2790⟩,Z3668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34640 ok34640)
