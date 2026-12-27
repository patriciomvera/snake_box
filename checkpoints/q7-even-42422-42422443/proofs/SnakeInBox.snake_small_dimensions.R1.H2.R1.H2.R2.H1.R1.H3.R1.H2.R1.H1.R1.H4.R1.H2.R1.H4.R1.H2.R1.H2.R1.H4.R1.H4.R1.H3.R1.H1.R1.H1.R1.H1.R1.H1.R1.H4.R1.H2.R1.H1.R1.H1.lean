import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s31083 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211631) (lf 57349) (lf 57349)) (node (lf 12953329817) (lf 774704905331245084) (lf 12953329817) (lf 12953329817)) (node (lf 106115691421857) (lf 81372987424776) (lf 106115691421857) (lf 106115691421857)) (node (lf 1657395039200706664) (lf 130854501072956) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10268778629) (lf 702645114081869848) (lf 10268778629) (lf 10268778629)) (node (lf 1342130966965370914) (lf 1144030862041284692) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 128657491771530) (lf 1062946278478807052) (lf 128657491771530) (lf 128657491771530)) (lf 8389615723)) (node (node (lf 10268893319) (lf 102263910432826) (lf 10268893319) (lf 10268893319)) (node (lf 16443154581) (lf 846775146168942612) (lf 16443154581) (lf 16443154581)) (node (lf 12913288357382577569822) (lf 6936696429023057936404) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 141304359002361)) (node (node (lf 51131384569877) (lf 139649520484396) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221977645) (lf 891820490371940420) (lf 35738221977645) (lf 35738221977645)) (node (lf 66528037642281) (lf 999895885037682720) (lf 66528037642281) (lf 66528037642281)) (lf 3473717))) (node (node (node (lf 1138823) (lf 3473785) (lf 1138823) (lf 1138823)) (node (lf 15369412777) (lf 8412670146501176623132) (lf 15369412777) (lf 15369412777)) (node (lf 9445602264933595545760) (lf 107761266884616) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2056403) (lf 130855037943876) (lf 2056403) (lf 2056403))) (node (node (lf 1171471) (lf 954870333855924252) (lf 1171471) (lf 1171471)) (node (lf 1062952877965025420) (lf 135805658841139) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8043744303020015894674) (lf 129751768203276) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 68727732019293)) (node (node (lf 88520954912905) (lf 1135023667417153620) (lf 88520954912905) (lf 88520954912905)) (node (lf 2023615) (lf 10335182874) (lf 2023615) (lf 2023615)) (node (lf 15504023779) (lf 882786896999645204) (lf 15504023779) (lf 15504023779)) (lf 3547567)) (node (node (lf 846763051944411276) (lf 136352327729216) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 139101174472891) (lf 1112519963132674118) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040960235) (lf 8560181050895361425440) (lf 16040960235) (lf 16040960235)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 13087506460) (lf 4630683653) (lf 4630683653)) (node (lf 15503532199) (lf 8486276985408123666472) (lf 15503532199) (lf 15503532199)) (node (lf 11953940565910645915652) (lf 9445777875628221857800) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712114389) (lf 140750776959046) (lf 16712114389) (lf 16712114389))) (node (node (lf 14161191059) (lf 1116979578335592478) (lf 14161191059) (lf 14161191059)) (node (lf 1071961176731410574) (lf 1153019920025387016) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122609976631495) (lf 8191075022739054264334) (lf 122609976631495) (lf 122609976631495)) (lf 1153060609606975676)) (node (node (lf 10404369013426366930962) (lf 1144052853146370172) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 16711622837) (lf 87967104655392) (lf 16711622837) (lf 16711622837)) (node (lf 134706081112293) (lf 9445804903823055896596) (lf 134706081112293) (lf 134706081112293)) (lf 3260687)) (node (node (lf 105014166282383) (lf 139654889193596) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905906333) (lf 15973376110) (lf 139100905906333) (lf 139100905906333)) (node (lf 13429788193594314358828) (lf 12617908284) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3342667))) (node (node (node (lf 9597689991) (lf 14228676692) (lf 9597689991) (lf 9597689991)) (node (lf 11879653513) (lf 1116987273641852972) (lf 11879653513) (lf 11879653513)) (node (lf 1908933) (lf 6936669403027247153164) (lf 1908933) (lf 1908933)) (node (lf 2023639) (lf 140753058660456) (lf 2023639) (lf 2023639))) (node (node (lf 117108525703317) (lf 1116999921515298860) (lf 117108525703317) (lf 117108525703317)) (node (lf 417811) (lf 1112516660705427468) (lf 417811) (lf 417811)) (node (lf 14698569883) (lf 9530212366) (lf 14698569883) (lf 14698569883)) (lf 9445881521099734106334)) (node (node (lf 33537319477275) (lf 10469900316) (lf 33537319477275) (lf 33537319477275)) (node (lf 855787295844221082) (lf 891816085010481203) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 131407143526599) (lf 8560172040397571784730) (lf 131407143526599) (lf 131407143526599)) (lf 3178785)) (node (node (lf 1318945) (lf 1035911484695953432) (lf 1318945) (lf 1318945)) (node (lf 12953575599) (lf 1153049056546455603) (lf 12953575599) (lf 12953575599)) (node (lf 110620845065368920025317422) (lf 129754184122460) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3318163)))) (node (node (node (node (lf 155655) (lf 3441009) (lf 155655) (lf 155655)) (node (lf 811043) (lf 6862972507520915324956) (lf 811043) (lf 811043)) (node (lf 106115557171377) (lf 84671522357256) (lf 106115557171377) (lf 106115557171377)) (node (lf 811059) (lf 1071960072789917756) (lf 811059) (lf 811059))) (node (node (lf 1155211) (lf 1135014318682636312) (lf 1155211) (lf 1155211)) (node (lf 7315234829) (lf 1117018059967430756) (lf 7315234829) (lf 7315234829)) (node (lf 7449862223) (lf 7305793435686459179020) (lf 7449862223) (lf 7449862223)) (lf 17114833147)) (node (node (lf 10671546503) (lf 1144021520219095098) (lf 10671546503) (lf 10671546503)) (node (lf 516135) (lf 9933086740) (lf 516135) (lf 516135)) (node (lf 14967038111) (lf 8560009907512451268628) (lf 14967038111) (lf 14967038111)) (lf 17249067201)) (node (node (lf 103914654638235) (lf 126455917625396) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723839311917) (lf 1112516664463523908) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638257833) (lf 846764697050382368) (lf 15638257833) (lf 15638257833)) (lf 3522871))) (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 810742502202294404) (lf 9298113862040845713436) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 565315) (lf 8781541966586139164680) (lf 565315) (lf 565315)) (node (lf 1728691) (lf 1153029265337057348) (lf 1728691) (lf 1728691))) (node (node (lf 1216014783430770703) (lf 1116978478823964700) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 7449468943) (lf 720650710592782344) (lf 7449468943) (lf 7449468943)) (node (lf 51132995510293) (lf 1152998479011479564) (lf 51132995510293) (lf 51132995510293)) (lf 68727329366109)) (node (node (lf 6789122479188201341064) (lf 125357412712548) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653869361316282518) (lf 1112516661644951578) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15504007331) (lf 9445624759837960749076) (lf 15504007331) (lf 15504007331)) (lf 3227913)) (node (node (lf 52229017165851) (lf 136353669906516) (lf 52229017165851) (lf 52229017165851)) (node (lf 103916399599773) (lf 14898937907) (lf 103916399599773) (lf 103916399599773)) (node (lf 16846282987) (lf 127554087092256) (lf 16846282987) (lf 16846282987)) (lf 3293509))) (node (node (node (lf 10000375941) (lf 13087604776) (lf 10000375941) (lf 10000375941)) (node (lf 15503581351) (lf 1035920280788975656) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276495052932) (lf 5682263784414951669772) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16980549813) (lf 9445777909713082318918) (lf 16980549813) (lf 16980549813))) (node (node (lf 29139004497941) (lf 1026927928699289640) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783081) (lf 1112477078286237708) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108003719927611542) (lf 11812323342) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2089087)) (node (node (lf 120409073885339) (lf 116558433779736) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416524441) (lf 1044933530578911264) (lf 12416524441) (lf 12416524441)) (node (lf 15638241477) (lf 8560009910810986151962) (lf 15638241477) (lf 15638241477)) (lf 3490067)) (node (node (lf 122606218076311) (lf 9297861658262689251352) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298023808194401632412) (lf 17180917879) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 138554371817700) (lf 1044942877501489220) (lf 138554371817700) (lf 138554371817700)) (lf 3408215))) (node (node (node (lf 10134610055) (lf 15302418532) (lf 10134610055) (lf 10134610055)) (node (lf 101716705222793) (lf 9297996781644673400884) (lf 101716705222793) (lf 101716705222793)) (node (lf 127556637982856) (lf 693631314603229196) (lf 127556637982856) (lf 127556637982856)) (node (lf 13872528070710259515448) (lf 1044957166320730204) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6641530511650192507012) (lf 107214061568046) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466515) (lf 1112519959240359948) (lf 1466515) (lf 1466515)) (node (lf 51133398294557) (lf 130851414065166) (lf 51133398294557) (lf 51133398294557)) (lf 9408965512754617893054)) (node (node (lf 51129237069845) (lf 94569274638376) (lf 51129237069845) (lf 51129237069845)) (node (lf 1126004372998078618) (lf 16577429564) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076870068535266164902) (lf 122056126218266) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408169)) (node (node (lf 10625612834976808796184) (lf 6862945485923151052828) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819325087) (lf 1153057310265835630) (lf 12819325087) (lf 12819325087)) (node (lf 140203773485231) (lf 8560172059089269456956) (lf 140203773485231) (lf 140203773485231)) (lf 3457381)))) (node (node (node (node (lf 548883) (lf 3424627) (lf 548883) (lf 548883)) (node (lf 12148088995) (lf 7084360458003596869660) (lf 12148088995) (lf 12148088995)) (node (lf 141300197728433) (lf 8560009900915381501960) (lf 141300197728433) (lf 141300197728433)) (node (lf 2007267) (lf 108864805060676) (lf 2007267) (lf 2007267))) (node (node (lf 147336437276676) (lf 878296495806578716) (lf 147336437276676) (lf 147336437276676)) (node (lf 15906250925) (lf 1135043453861691504) (lf 15906250925) (lf 15906250925)) (node (lf 6107603027) (lf 8707745985290935238668) (lf 6107603027) (lf 6107603027)) (lf 17114816747)) (node (node (lf 13745439023113) (lf 105562445316160) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515687) (lf 1044916485397217300) (lf 1515687) (lf 1515687)) (node (lf 1144036915530088606) (lf 1044931880506163220) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 17249018049)) (node (node (lf 88521223348365) (lf 105565599039546) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570745373) (lf 13288128563) (lf 68723570745373) (lf 68723570745373)) (node (lf 16712016041) (lf 7305793446681575456800) (lf 16712016041) (lf 16712016041)) (lf 3178813))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 1026919682631024772) (lf 9298185919634883772444) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 1614019) (lf 129751499767816) (lf 1614019) (lf 1614019)) (node (lf 8121131093) (lf 8781713136357328388164) (lf 8121131093) (lf 8121131093))) (node (node (lf 95667109314694) (lf 1144000076588236828) (lf 95667109314694) (lf 95667109314694)) (node (lf 105015240155279) (lf 9127223304) (lf 105015240155279) (lf 105015240155279)) (node (lf 134154714497220) (lf 9445804899425009385484) (lf 134154714497220) (lf 134154714497220)) (lf 141304224768189)) (node (node (lf 828750302635278472) (lf 1117019164512288870) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362543145) (lf 1112492472791433248) (lf 4362543145) (lf 4362543145)) (node (lf 59930162520133) (lf 129752305074196) (lf 59930162520133) (lf 59930162520133)) (lf 3195149)) (node (node (lf 52228882915343) (lf 136354743648356) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557138589) (lf 15570722920) (lf 106115557138589) (lf 106115557138589)) (node (lf 68727060930661) (lf 1044923081460252704) (lf 68727060930661) (lf 68727060930661)) (lf 3227975))) (node (node (node (lf 13221666949) (lf 13087653934) (lf 13221666949) (lf 13221666949)) (node (lf 1333122668064743462) (lf 7084360466799689891884) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 12027736546106338197510) (lf 7231790286609372577804) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9298276040562678857908) (lf 15972810844) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 83418980732527781374738436) (lf 1135014319756378152) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318457409704) (lf 9395658764) (lf 97318457409704) (lf 97318457409704)) (node (lf 6241869907) (lf 8560136005003482988558) (lf 6241869907) (lf 6241869907)) (lf 115457138711704186634747966)) (node (node (lf 6862900449933387776138) (lf 92369446043676) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1531963) (lf 1112519960582537248) (lf 1531963) (lf 1531963)) (node (lf 16443547845) (lf 1062946279418331162) (lf 16443547845) (lf 16443547845)) (lf 3375385)) (node (node (lf 122606218043535) (lf 7822203197156533583896) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592315) (lf 130849266434099) (lf 4362592315) (lf 4362592315)) (node (lf 138554371768492) (lf 13288996934) (lf 138554371768492) (lf 138554371768492)) (lf 3195229))) (node (node (node (lf 13356032135) (lf 917571) (lf 13356032135) (lf 13356032135)) (node (lf 3959808045) (lf 954868681635692608) (lf 3959808045) (lf 3959808045)) (node (lf 876611) (lf 6936696424625011425292) (lf 876611) (lf 876611)) (node (lf 141303956185273) (lf 1071986461069115484) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7822230220957683957892) (lf 1144021519413788718) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11363716797751741530132) (lf 9529876494) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1567320846287716380) (lf 8707908115977032499214) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 70927023841345)) (node (node (lf 18143888187405) (lf 11275206696) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738222026781) (lf 1044938474622779443) (lf 35738222026781) (lf 35738222026781)) (node (lf 66527500755045) (lf 140747824168986) (lf 66527500755045) (lf 66527500755045)) (lf 3162411)) (node (node (lf 106113677910173) (lf 9150341751067296202780) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325151) (lf 9445363544462503018504) (lf 17114325151) (lf 17114325151)) (node (lf 139654017663150) (lf 891816086486958140) (lf 139654017663150) (lf 139654017663150)) (lf 3457383)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 15369412771) (lf 837755300114546716) (lf 15369412771) (lf 15369412771)) (node (lf 141300197695649) (lf 7305757404690416893960) (lf 141300197695649) (lf 141300197695649)) (node (lf 2023651) (lf 13154091076) (lf 2023651) (lf 2023651))) (node (node (lf 774704907278172292) (lf 878300893853155356) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12684992653) (lf 135802302988339) (lf 12684992653) (lf 12684992653)) (node (lf 14295916691) (lf 8560181039900245147660) (lf 14295916691) (lf 14295916691)) (lf 16846119099)) (node (node (lf 10330428900450345598996) (lf 1135014321366990912) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1466535) (lf 1112477079225761818) (lf 1466535) (lf 1466535)) (node (lf 2105505) (lf 8560136008302017871892) (lf 2105505) (lf 2105505)) (lf 3227907)) (node (node (lf 6936696433977169445004) (lf 136351925076026) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 95509714830349899516968988) (lf 108857825738803) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 893035) (lf 8707745996286051516448) (lf 893035) (lf 893035)) (lf 3408193))) (node (node (node (lf 1409359877) (lf 1138755) (lf 1409359877) (lf 1409359877)) (node (lf 3154452519) (lf 1116978477548830748) (lf 3154452519) (lf 3154452519)) (node (lf 1613893) (lf 1062924286098636808) (lf 1613893) (lf 1613893)) (node (lf 7852564565) (lf 122059079008326) (lf 7852564565) (lf 7852564565))) (node (node (lf 1812111379) (lf 837756401438113822) (lf 1812111379) (lf 1812111379)) (node (lf 131404458745999) (lf 98415418245128) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098995421161226388) (lf 792721504877150222) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 141304224653501)) (node (node (lf 50031738724379) (lf 139647305891952) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639529) (lf 10737836064) (lf 8120639529) (lf 8120639529)) (node (lf 130307766132963) (lf 1153002877057990676) (lf 130307766132963) (lf 130307766132963)) (lf 3326221)) (node (node (lf 88521357615247) (lf 16912449648) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472861) (lf 15839158380) (lf 139101174472861) (lf 139101174472861)) (node (lf 13429788193594314408036) (lf 8707908125872637149216) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3195211))) (node (node (node (lf 4764803079) (lf 13087752250) (lf 4764803079) (lf 4764803079)) (node (lf 15637749927) (lf 864785693971841068) (lf 15637749927) (lf 15637749927)) (node (lf 1035945575395639430) (lf 8559955859918876213260) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 974935) (lf 130856782774366) (lf 974935) (lf 974935))) (node (node (lf 99516339626131) (lf 878307491996762156) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 135799082024972) (lf 1466419) (lf 1466419)) (node (lf 6376087579) (lf 9445615749340171108366) (lf 6376087579) (lf 6376087579)) (lf 141304358887647)) (node (node (lf 8043618172539877081226) (lf 105563585773596) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8254873627) (lf 2023600) (lf 8254873627) (lf 8254873627)) (node (lf 61029808365639) (lf 8560136011600552755226) (lf 61029808365639) (lf 61029808365639)) (lf 3277083)) (node (node (lf 8191210140627843104918) (lf 954846691403137048) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228243487) (lf 1062977063395098728) (lf 4228243487) (lf 4228243487)) (node (lf 62129856897071) (lf 15839133804) (lf 62129856897071) (lf 62129856897071)) (lf 3342685))) (node (node (node (lf 1188972292462395396) (lf 16912572540) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1342104577880981538) (lf 9298276011418640646208) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1925315) (lf 8560009903114404757516) (lf 1925315) (lf 1925315)) (node (lf 1121531563521933496) (lf 9445795942803289505896) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5838675991) (lf 107214464221236) (lf 5838675991) (lf 5838675991)) (node (lf 16443187381) (lf 78071500005390) (lf 16443187381) (lf 16443187381)) (node (lf 52232909938719) (lf 7231817312605183361044) (lf 52232909938719) (lf 52232909938719)) (lf 70926889590897)) (node (node (lf 51129505521677) (lf 126455380754476) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860085) (lf 1112518862949941308) (lf 68723570860085) (lf 68723570860085)) (node (lf 66527500754985) (lf 8560289133987883630618) (lf 66527500754985) (lf 66527500754985)) (lf 3326251)) (node (node (lf 12953329823) (lf 6862963500321660567580) (lf 12953329823) (lf 12953329823)) (node (lf 11806492703664705601592) (lf 8190993954647226564616) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 70926084202601) (lf 12617220156) (lf 70926084202601) (lf 70926084202601)) (lf 3244397))))) (node (node (node (node (node (lf 155653) (lf 3244399) (lf 155653) (lf 155653)) (node (lf 864779649745649816) (lf 9150359765465805717532) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115691323553) (lf 666607517815701512) (lf 106115691323553) (lf 106115691323553)) (node (lf 1007733) (lf 140750105870396) (lf 1007733) (lf 1007733))) (node (node (lf 11342520453) (lf 878287699444989976) (lf 11342520453) (lf 11342520453)) (node (lf 1417261) (lf 9372081013107238862932) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 7231970430594467725324) (lf 6375989319) (lf 6375989319)) (lf 8389615675)) (node (node (lf 14429659287) (lf 107214866874426) (lf 14429659287) (lf 14429659287)) (node (lf 9002857885867424759956) (lf 891794094777851924) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 17114587355) (lf 7231844334202947633172) (lf 17114587355) (lf 17114587355)) (lf 17249067261)) (node (node (lf 51131384569869) (lf 136351119769646) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221977629) (lf 1112497972765573188) (lf 35738221977629) (lf 35738221977629)) (node (lf 15638257893) (lf 1044931881311469600) (lf 15638257893) (lf 15638257893)) (lf 3359031))) (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 15369314437) (lf 8486457122796149047324) (lf 15369314437) (lf 15369314437)) (node (lf 9445602264933595480224) (lf 8560172030501967134728) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2056371) (lf 140750642741316) (lf 2056371) (lf 2056371))) (node (node (lf 1215997190170861574) (lf 1035935127148740636) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1433647) (lf 806221308240166920) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 130851279847436) (lf 1744981) (lf 1744981)) (lf 70926889492573)) (node (node (lf 101715631349909) (lf 1144030866671910996) (lf 101715631349909) (lf 101715631349909)) (node (lf 1368215) (lf 16577151002) (lf 1368215) (lf 1368215)) (node (lf 15772459235) (lf 8707745989688981749780) (lf 15772459235) (lf 15772459235)) (lf 3383707)) (node (node (lf 846764701413179532) (lf 138551351017536) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 103916399665325) (lf 1153057307581481030) (lf 103916399665325) (lf 103916399665325)) (node (lf 15906726115) (lf 9445624766435030515744) (lf 15906726115) (lf 15906726115)) (lf 3195205))) (node (node (node (lf 9463472261) (lf 10604339230) (lf 9463472261) (lf 9463472261)) (node (lf 11745419427) (lf 8486529186987256873000) (lf 11745419427) (lf 11745419427)) (node (lf 15369674949) (lf 9445795890026731372552) (lf 15369674949) (lf 15369674949)) (node (lf 16712114357) (lf 1071965570348056646) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161240211) (lf 1134993976845107230) (lf 14161240211) (lf 14161240211)) (node (lf 1071961176664227982) (lf 1153057303420731400) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609976533143) (lf 8560009904213916385294) (lf 122609976533143) (lf 122609976533143)) (lf 1153060609606910140)) (node (node (lf 87421711769747) (lf 1144052856904466556) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526441) (lf 98417028857888) (lf 12953526441) (lf 12953526441)) (node (lf 130307766132933) (lf 6936696432321592819738) (lf 130307766132933) (lf 130307766132933)) (lf 3293455)) (node (node (lf 122606352326799) (lf 8412417942723020161048) (lf 122606352326799) (lf 122606352326799)) (node (lf 7084401006900703232156) (lf 15972884590) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 139104127639781) (lf 1062952877964492860) (lf 139104127639781) (lf 139104127639781)) (lf 3391829))) (node (node (node (lf 10134560903) (lf 14362435670) (lf 10134560903) (lf 10134560903)) (node (lf 15637815465) (lf 1144008871808729132) (lf 15637815465) (lf 15637815465)) (node (lf 1613961) (lf 7231817308207136849932) (lf 1613961) (lf 1613961)) (node (lf 2039929) (lf 130857722298476) (lf 2039929) (lf 2039929))) (node (node (lf 99516071190661) (lf 1135014320024813612) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482931) (lf 1062947927746248716) (lf 1482931) (lf 1482931)) (node (lf 16846119067) (lf 122055320911886) (lf 16846119067) (lf 16846119067)) (lf 9445881521099734106302)) (node (node (lf 51129505521691) (lf 136349911810076) (lf 51129505521691) (lf 51129505521691)) (node (lf 1126004373065261234) (lf 1112497972228702268) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9076870068535266394310) (lf 8707745992987516633114) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211553)) (node (node (lf 35736342749209) (lf 9150620972045170425880) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575583) (lf 1153049059969204328) (lf 12953575583) (lf 12953575583)) (node (lf 110621361578709332567638062) (lf 1044957171152650334) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3342687)))) (node (node (node (node (lf 286727) (lf 3457393) (lf 286727) (lf 286727)) (node (lf 1368227) (lf 7822203199355556839452) (lf 1368227) (lf 1368227)) (node (lf 106115557171361) (lf 693629115579973640) (lf 106115557171361) (lf 106115557171361)) (node (lf 111830139851395718072385586) (lf 8560289152679581302844) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1171595) (lf 711654512359882780) (lf 1171595) (lf 1171595)) (node (lf 59927477723149) (lf 9298276031209849946212) (lf 59927477723149) (lf 59927477723149)) (node (lf 6375989263) (lf 107761535320076) (lf 6375989263) (lf 6375989263)) (lf 16980599019)) (node (node (lf 14429708439) (lf 954870336271843392) (lf 14429708439) (lf 14429708439)) (node (lf 93696104730989123072213014) (lf 16577101844) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 17114587295) (lf 9445453623052120358932) (lf 17114587295) (lf 17114587295)) (lf 17249050873)) (node (node (lf 86322065875085) (lf 12080513076) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311901) (lf 1112519962998456388) (lf 68723839311901) (lf 68723839311901)) (node (lf 16712016101) (lf 8560136014899087638560) (lf 16712016101) (lf 16712016101)) (lf 3359035))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 1026919682631073954) (lf 8486529180390187106332) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 581699) (lf 9127559176) (lf 581699) (lf 581699)) (node (lf 9224480056518695862450) (lf 8707908145663846449220) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9961593105864873598982) (lf 1116999920441557020) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 61026049777679) (lf 96766150467592) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308438262509879316) (lf 8707908114877520871436) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 68726792364093)) (node (node (lf 720660063086346376) (lf 1117018065000661092) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1515577) (lf 1071941381091909658) (lf 1515577) (lf 1515577)) (node (lf 8634112179769926238370) (lf 9932865556) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3260681)) (node (node (lf 18144022421519) (lf 138552693194836) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100906021037) (lf 14899634270) (lf 139100906021037) (lf 139100906021037)) (node (lf 1126030764565946594) (lf 129753110380576) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3342661))) (node (node (node (lf 1155205) (lf 11543863340) (lf 1155205) (lf 1155205)) (node (lf 15503515783) (lf 9150620980841263448104) (lf 15503515783) (lf 15503515783)) (node (lf 1630279) (lf 5903624713299868942348) (lf 1630279) (lf 1630279)) (node (lf 16443547861) (lf 14898937948) (lf 16443547861) (lf 16443547861))) (node (node (lf 46732801155093) (lf 1035935127954047016) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751766697) (lf 1112492471449255948) (lf 106114751766697) (lf 106114751766697)) (node (lf 1108007568553853078) (lf 999895883829723150) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 70927023726687)) (node (node (lf 102815008776339) (lf 10201464856) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622825) (lf 1044923082466983968) (lf 16711622825) (lf 16711622825)) (node (lf 134706081079493) (lf 891809493577941018) (lf 134706081079493) (lf 134706081079493)) (lf 3178773)) (node (node (lf 105014032031887) (lf 8412471985918548705304) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298010295745849426076) (lf 17181892736) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 130307833233580) (lf 1062957276011003972) (lf 130307833233580) (lf 130307833233580)) (lf 3473751))) (node (node (node (lf 11208351879) (lf 15436177510) (lf 11208351879) (lf 11208351879)) (node (lf 128105521225897) (lf 9298023803242437673012) (lf 128105521225897) (lf 128105521225897)) (node (lf 745551) (lf 8559982881516640485388) (lf 745551) (lf 745551)) (node (lf 13872496543863466164280) (lf 1062977062656868444) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7822122132367603810436) (lf 1116999921649516590) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482805) (lf 1153019920293822476) (lf 1482805) (lf 1482805)) (node (lf 68725718556701) (lf 140747018862606) (lf 68725718556701) (lf 68725718556701)) (lf 2105473)) (node (node (lf 33537051025421) (lf 102265856147496) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548349) (lf 103360267518003) (lf 1548349) (lf 1548349)) (node (lf 9076870067985174806694) (lf 127553684439066) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424553)) (node (node (lf 1297071879269629980) (lf 8412471988117571960860) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 17114325179) (lf 5239505895649074839560) (lf 17114325179) (lf 17114325179)) (node (lf 140203773452463) (lf 8707746011679214305340) (lf 140203773452463) (lf 140203773452463)) (lf 3359079)))) (node (node (node (node (lf 548899) (lf 3506547) (lf 548899) (lf 548899)) (node (lf 15369314467) (lf 7084387479601361141788) (lf 15369314467) (lf 15369314467)) (node (lf 141300197728417) (lf 8707583853505326350344) (lf 141300197728417) (lf 141300197728417)) (node (lf 2007251) (lf 8560181070686570725444) (lf 2007251) (lf 2007251))) (node (node (lf 147337511018500) (lf 783712106397941788) (lf 147337511018500) (lf 147337511018500)) (node (lf 103915728511117) (lf 1144050653250650224) (lf 103915728511117) (lf 103915728511117)) (node (lf 5704933395) (lf 9445615748240659480588) (lf 5704933395) (lf 5704933395)) (lf 17114816731)) (node (node (lf 18143619768329) (lf 107215269527616) (lf 18143619768329) (lf 18143619768329)) (node (lf 1515671) (lf 1112516661242298388) (lf 1515671) (lf 1515671)) (node (lf 2105567) (lf 7231970434992514236436) (lf 2105567) (lf 2105567)) (lf 1157564759124410560)) (node (node (lf 103914654638229) (lf 125356808634426) (lf 103914654638229) (lf 103914654638229)) (node (lf 95507501207548606221221916) (lf 13289021510) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1117020816129425576) (lf 107762877497376) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3309885))) (node (node (node (lf 1597603) (lf 3441023) (lf 1597603) (lf 1597603)) (node (lf 1026919682631073924) (lf 9371972895929856196636) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 1630403) (lf 130851011411976) (lf 1630403) (lf 1630403)) (node (lf 8121131061) (lf 9445795923012080205892) (lf 8121131061) (lf 8121131061))) (node (node (lf 95668115988618) (lf 1144021518205829148) (lf 95668115988618) (lf 95668115988618)) (node (lf 131404458762415) (lf 12013600776) (lf 131404458762415) (lf 131404458762415)) (node (lf 117112082825364) (lf 81373390077966) (lf 117112082825364) (lf 117112082825364)) (lf 139105067180221)) (node (node (lf 828750302635262088) (lf 1144040762276560998) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4362543129) (lf 1112496870838009888) (lf 4362543129) (lf 4362543129)) (node (lf 59930430971973) (lf 130851816718356) (lf 59930430971973) (lf 59930430971973)) (lf 3244301)) (node (node (lf 52231030431759) (lf 15435956326) (lf 52231030431759) (lf 52231030431759)) (node (lf 139101174472885) (lf 15570231400) (lf 139101174472885) (lf 139101174472885)) (node (lf 62129722662957) (lf 1062937480238170144) (lf 62129722662957) (lf 62129722662957)) (lf 3293511))) (node (node (node (lf 1613957) (lf 12080734260) (lf 1613957) (lf 1613957)) (node (lf 10920940896786378440712) (lf 9297969755648862617644) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12027736550504384708614) (lf 7305577262904345001996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 991351) (lf 17180917852) (lf 991351) (lf 991351))) (node (node (lf 83418980840616371454885892) (lf 1144021519011135528) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105564995961004) (lf 12013633548) (lf 105564995961004) (lf 105564995961004)) (node (lf 8255152219) (lf 107761669537806) (lf 8255152219) (lf 8255152219)) (lf 115457138711704186634616894)) (node (node (lf 8043492070650799079562) (lf 95667980976156) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094124059) (lf 1441843) (lf 4094124059) (lf 4094124059)) (node (lf 9003074085041039229124) (lf 7231970438291049119770) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3473689)) (node (node (lf 122608365592719) (lf 9150395792063801491480) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592303) (lf 140754065293404) (lf 4362592303) (lf 4362592303)) (node (lf 1957999) (lf 1441884) (lf 1957999) (lf 1957999)) (lf 3244381))) (node (node (node (lf 7305658333200028598407) (lf 1597552) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7181033517) (lf 9298113881832055013440) (lf 7181033517) (lf 7181033517)) (node (lf 876635) (lf 7231844329804901122060) (lf 876635) (lf 876635)) (node (lf 1153058410315284712) (lf 1153052355081388124) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 7822230220957885309060) (lf 878307492533633076) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12685090997) (lf 12013649934) (lf 12685090997) (lf 12685090997)) (node (lf 12839492372788973043740) (lf 9445777878926756741134) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023808625)) (node (node (lf 33537319477269) (lf 136350717116456) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723839311931) (lf 1044938479656304700) (lf 68723839311931) (lf 68723839311931)) (node (lf 57731273498665) (lf 1044919782925369370) (lf 57731273498665) (lf 57731273498665)) (lf 3195179)) (node (node (lf 10805829789) (lf 9297915703657241051164) (lf 10805829789) (lf 10805829789)) (node (lf 1581121) (lf 6936615357632695353352) (lf 1581121) (lf 1581121)) (node (lf 139654017630382) (lf 8191246184813662093372) (lf 139654017630382) (lf 139654017630382)) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 12148121769) (lf 9150422815860589019164) (lf 12148121769) (lf 12148121769)) (node (lf 141300197630113) (lf 103363220307976) (lf 141300197630113) (lf 141300197630113)) (node (lf 2023635) (lf 122058944790596) (lf 2023635) (lf 2023635))) (node (node (lf 85771370446980) (lf 837755301926486044) (lf 85771370446980) (lf 85771370446980)) (node (lf 15906349229) (lf 135802974158899) (lf 15906349229) (lf 15906349229)) (node (lf 14698602707) (lf 9395994636) (lf 14698602707) (lf 14698602707)) (lf 9372081034554964132026)) (node (node (lf 88520954929301) (lf 1144021520621748288) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466519) (lf 846761396367941658) (lf 1466519) (lf 1466519)) (node (lf 17181687968) (lf 8781496937186935144468) (lf 17181687968) (lf 17181687968)) (lf 3252619)) (node (node (lf 720662262378037388) (lf 138550948364346) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115557187765) (lf 135802974339142) (lf 106115557187765) (lf 106115557187765)) (node (lf 8255299691) (lf 8781532972581023940640) (lf 8255299691) (lf 8255299691)) (lf 3440961))) (node (node (node (lf 4630585349) (lf 10201686040) (lf 4630585349) (lf 4630585349)) (node (lf 6912548903) (lf 1134992876326748188) (lf 6912548903) (lf 6912548903)) (node (lf 1459221260487139394) (lf 1071931485487595528) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7852564533) (lf 127556637229126) (lf 7852564533) (lf 7852564533))) (node (node (lf 82814444134824463330082835) (lf 864777999202385950) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 855780697969049742) (lf 135798813589512) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 134154714382484) (lf 6936696425724523053070) (lf 134154714382484) (lf 134154714382484)) (lf 139104664527037)) (node (node (lf 10404224882845128286226) (lf 139651063988336) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12953526453) (lf 12013797408) (lf 12953526453) (lf 12953526453)) (node (lf 130307497681093) (lf 8560289130689348747284) (lf 130307497681093) (lf 130307497681093)) (lf 3162383)) (node (node (lf 105014166282395) (lf 17046683760) (lf 105014166282395) (lf 105014166282395)) (node (lf 103915996946589) (lf 15838666860) (lf 103915996946589) (lf 103915996946589)) (node (lf 13429734148749317144620) (lf 8781695102167609573408) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3244363))) (node (node (node (lf 1543626759) (lf 12886040640) (lf 1543626759) (lf 1543626759)) (node (lf 97318121824393) (lf 9298023798844391161900) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630405) (lf 9445399575458545303564) (lf 1630405) (lf 1630405)) (node (lf 2040055) (lf 140752387571806) (lf 2040055) (lf 2040055))) (node (node (lf 117110136283283) (lf 1026927928967725100) (lf 117110136283283) (lf 117110136283283)) (node (lf 434227) (lf 999897532962947084) (lf 434227) (lf 434227)) (node (lf 14967070931) (lf 108861181181966) (lf 14967070931) (lf 14967070931)) (lf 141304358887615)) (node (node (lf 1286173) (lf 116558702215196) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 11811913779) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 108203214782563847118798886) (lf 8781496940485470027802) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293467)) (node (node (lf 8191210140627843104910) (lf 8486529178191163850776) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341871) (lf 1071984266676387944) (lf 8523341871) (lf 8523341871)) (node (lf 69826572574767) (lf 15973351534) (lf 69826572574767) (lf 69826572574767)) (lf 3162463))) (node (node (node (lf 1188972293469052934) (lf 16913031292) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1342130966160048162) (lf 1026937270790029396) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1925339) (lf 882802293383659532) (lf 1925339) (lf 1925339)) (node (lf 1153058410315186360) (lf 9445804950002544263272) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5838725143) (lf 1116999922052169780) (lf 5838725143) (lf 5838725143)) (node (lf 12685058197) (lf 1044933529370951694) (lf 12685058197) (lf 12685058197)) (node (lf 69825364451359) (lf 84672327663636) (lf 69825364451359) (lf 69825364451359)) (lf 70926889590849)) (node (node (lf 51131384602653) (lf 11543642156) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064438813) (lf 1071960072789655603) (lf 33539064438813) (lf 33539064438813)) (node (lf 66528037642341) (lf 9445732849527552720922) (lf 66528037642341) (lf 66528037642341)) (lf 3375413)) (node (node (lf 106113677893785) (lf 7084324429206577840156) (lf 106113677893785) (lf 106113677893785)) (node (lf 96718788228421268288241696) (lf 8559928836122088685576) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 70926084186217) (lf 122058407919676) (lf 70926084186217) (lf 70926084186217)) (lf 3309933))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 9297933718055750565916) (lf 1335331) (lf 1335331)) (node (lf 141300197744817) (lf 8559955857719852957704) (lf 141300197744817) (lf 141300197744817)) (node (lf 958515) (lf 1044938474623041596) (lf 958515) (lf 958515))) (node (node (lf 11342651529) (lf 83572212760600) (lf 11342651529) (lf 11342651529)) (node (lf 4094009357) (lf 1035953266137808996) (lf 4094009357) (lf 4094009357)) (node (lf 7449731143) (lf 103363488743436) (lf 7449731143) (lf 7449731143)) (lf 8523833435)) (node (node (lf 10671546515) (lf 1116999922454822970) (lf 10671546515) (lf 10671546515)) (node (lf 466995) (lf 9932529684) (lf 466995) (lf 466995)) (node (lf 14967070879) (lf 87970862596116) (lf 14967070879) (lf 14967070879)) (lf 141304359002305)) (node (node (lf 88521223397525) (lf 102266661453876) (lf 88521223397525) (lf 88521223397525)) (node (lf 68723839311925) (lf 13154803780) (lf 68723839311925) (lf 68723839311925)) (node (lf 128108608659625) (lf 1062946279820984352) (lf 128108608659625) (lf 128108608659625)) (lf 3408183))) (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 12148121733) (lf 954848890426392604) (lf 12148121733) (lf 12148121733)) (node (lf 9445602264933327044768) (lf 9445615746041636225032) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1859795) (lf 1044942872669552708) (lf 1859795) (lf 1859795))) (node (node (lf 1216014782356905990) (lf 85771236016156) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 3154436111) (lf 666607515064238088) (lf 3154436111) (lf 3154436111)) (node (lf 51132995625029) (lf 140746884644876) (lf 51132995625029) (lf 51132995625029)) (lf 70926889492541)) (node (node (lf 101715094446217) (lf 1135024763170685014) (lf 101715094446217) (lf 101715094446217)) (node (lf 2023591) (lf 84668569772058) (lf 2023591) (lf 2023591)) (node (lf 15369789603) (lf 108861583835156) (lf 15369789603) (lf 15369789603)) (lf 3178761)) (node (node (lf 1302559) (lf 139650862661696) (lf 1302559) (lf 1302559)) (node (lf 103916399665309) (lf 1466460) (lf 103916399665309) (lf 103916399665309)) (node (lf 16846266603) (lf 10738171936) (lf 16846266603) (lf 16846266603)) (lf 3227973))) (node (node (node (lf 10000343173) (lf 13087522846) (lf 10000343173) (lf 10000343173)) (node (lf 15503515811) (lf 1026913081534218280) (lf 15503515811) (lf 15503515811)) (node (lf 14295801989) (lf 78074720927756) (lf 14295801989) (lf 14295801989)) (node (lf 16980549861) (lf 8781650087062056714310) (lf 16980549861) (lf 16980549861))) (node (node (lf 7748434236364146507923) (lf 878307491728326696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318524526761) (lf 806229005090111500) (lf 97318524526761) (lf 97318524526761)) (node (lf 1108007568553951430) (lf 8707583856803861233678) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1139548161054703804)) (node (node (lf 102815008792731) (lf 85772107743256) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526425) (lf 135800424202272) (lf 12953526425) (lf 12953526425)) (node (lf 15906709733) (lf 87971265249306) (lf 15906709733) (lf 15906709733)) (lf 3326223)) (node (node (lf 122608365609119) (lf 702645112269930520) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298023808194401697964) (lf 16577839214) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 139104127639725) (lf 13154779204) (lf 139104127639725) (lf 139104127639725)) (lf 3490133))) (node (node (node (lf 11208302727) (lf 14362894422) (lf 11208302727) (lf 11208302727)) (node (lf 12416524425) (lf 9298113871936450363438) (lf 12416524425) (lf 12416524425)) (node (lf 15637979273) (lf 7305604284502109274124) (lf 15637979273) (lf 15637979273)) (node (lf 13872528070710259515496) (lf 140753327095916) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 117110136316053) (lf 1144021519279570988) (lf 117110136316053) (lf 117110136316053)) (node (lf 1532083) (lf 1112518859728715788) (lf 1532083) (lf 1532083)) (node (lf 1126021967331868826) (lf 127552879132686) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 9445881521099733975230)) (node (node (lf 15944730714125) (lf 138548935098396) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 12616958003) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076870068535266394278) (lf 108861986488346) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277089)) (node (node (lf 35736342732825) (lf 1116976278525575192) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114341567) (lf 1153049056546578536) (lf 17114341567) (lf 17114341567)) (node (lf 110621361574202983892762670) (lf 107764756545596) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3514795)))) (node (node (node (node (lf 548871) (lf 3482023) (lf 548871) (lf 548871)) (node (lf 1859747) (lf 9297942725255005323292) (lf 1859747) (lf 1859747)) (node (lf 141300197728441) (lf 6936696422425988169736) (lf 141300197728441) (lf 141300197728441)) (node (lf 2023669) (lf 8707908141265799938108) (lf 2023669) (lf 2023669))) (node (node (lf 1269899) (lf 756690508633669660) (lf 1269899) (lf 1269899)) (node (lf 12685025453) (lf 1117019159479058534) (lf 12685025453) (lf 12685025453)) (node (lf 7449731087) (lf 882782498953134092) (lf 7449731087) (lf 7449731087)) (lf 16980599003)) (node (node (lf 7895918115861830975622) (lf 1026927930309902400) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515699) (lf 81370034888724) (lf 1515699) (lf 1515699)) (node (lf 122610245099679) (lf 11812372500) (lf 122610245099679) (lf 122610245099679)) (lf 141304224751809)) (node (node (lf 103914386186389) (lf 138550545711156) (lf 103914386186389) (lf 103914386186389)) (node (lf 33538661785629) (lf 1153029268759904324) (lf 33538661785629) (lf 33538661785629)) (node (lf 136904835899561) (lf 8707709967489032486944) (lf 136904835899561) (lf 136904835899561)) (lf 3391803))) (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 1026915284316078212) (lf 1026906484464451612) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 680003) (lf 122054918258696) (lf 680003) (lf 680003)) (node (lf 8389599349) (lf 8781695121958818873412) (lf 8389599349) (lf 8389599349))) (node (node (lf 96217938911367) (lf 1134992877333479452) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524477583) (lf 846751500763291656) (lf 97318524477583) (lf 97318524477583)) (node (lf 117112149942421) (lf 9445777877827245113356) (lf 117112149942421) (lf 117112149942421)) (lf 114852675792889672658419772)) (node (node (lf 828750302635278484) (lf 1135032463510175844) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4362543157) (lf 846764694902824992) (lf 4362543157) (lf 4362543157)) (node (lf 1876069) (lf 122055723565076) (lf 1876069) (lf 1876069)) (lf 3326217)) (node (node (lf 34636831121423) (lf 126459138850916) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021021) (lf 16577708126) (lf 139100906021021) (lf 139100906021021)) (node (lf 1941613) (lf 130852622024736) (lf 1941613) (lf 1941613)) (lf 3162439))) (node (node (node (lf 13221601413) (lf 13087637548) (lf 13221601413) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 1116985074618597416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736550504854511682) (lf 792714907673067532) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443547829) (lf 15570108508) (lf 16443547829) (lf 16443547829))) (node (node (lf 46732801187861) (lf 107213658914856) (lf 46732801187861) (lf 46732801187861)) (node (lf 864788446912544936) (lf 882803942651101196) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1794139) (lf 103363622961166) (lf 1794139) (lf 1794139)) (lf 69826438225983)) (node (node (lf 120407194820755) (lf 138548666662936) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622809) (lf 1112516662047604768) (lf 16711622809) (lf 16711622809)) (node (lf 16443613413) (lf 11812421658) (lf 16443613413) (lf 16443613413)) (lf 3227925)) (node (node (lf 122606218076303) (lf 8486258962213521129496) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808193998979228) (lf 127550328897587) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 138554371817644) (lf 1071964475265761348) (lf 138554371817644) (lf 138554371817644)) (lf 3539287))) (node (node (node (lf 13355835527) (lf 15436636262) (lf 13355835527) (lf 13355835527)) (node (lf 128104984289417) (lf 9298023806540972556346) (lf 128104984289417) (lf 128104984289417)) (node (lf 876623) (lf 9445426597056309575692) (lf 876623) (lf 876623)) (node (lf 141303956283577) (lf 1071984262045827164) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 7822230220957885309074) (lf 1135002772938129454) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11363716799950966136882) (lf 1153057303689166860) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1567320846287716436) (lf 1044913185855602702) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 70927023841401)) (node (node (lf 51129237069837) (lf 125355600674856) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026805) (lf 103366106251324) (lf 35738222026805) (lf 35738222026805)) (node (lf 1908841) (lf 129752707727386) (lf 1908841) (lf 1908841)) (lf 3457321)) (node (node (lf 1297071879269613592) (lf 8486258964412544385052) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 12819226783) (lf 6936606350433440595976) (lf 12819226783) (lf 12819226783)) (node (lf 139654017663206) (lf 9445615774628938547260) (lf 139654017663206) (lf 139654017663206)) (lf 3408231)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12148121763) (lf 7822257242551085383708) (lf 12148121763) (lf 12148121763)) (node (lf 106115288670369) (lf 9445453616455050592264) (lf 106115288670369) (lf 106115288670369)) (node (lf 2007219) (lf 8707755023276515573828) (lf 2007219) (lf 2007219))) (node (node (lf 147337511141389) (lf 878297595318222876) (lf 147337511141389) (lf 147337511141389)) (node (lf 130304812916909) (lf 1144052852273938544) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430150867) (lf 108861046964236) (lf 14430150867) (lf 14430150867)) (lf 17114816699)) (node (node (lf 18143619751945) (lf 1116999922857476160) (lf 18143619751945) (lf 18143619751945)) (node (lf 2023609) (lf 1062930883168067604) (lf 2023609) (lf 2023609)) (node (lf 1826977) (lf 103364025614356) (lf 1826977) (lf 1826977)) (lf 3162371)) (node (node (lf 103914654638221) (lf 126456320278586) (lf 103914654638221) (lf 103914654638221)) (node (lf 95509714830349899919622172) (lf 13288529990) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1925227) (lf 882793494069411872) (lf 1925227) (lf 1925227)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1035913683719208988) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 140746616209416) (lf 1728707) (lf 1728707)) (node (lf 8389566565) (lf 9445804930211334963268) (lf 8389566565) (lf 8389566565))) (node (node (lf 783713206178758790) (lf 774706006654812190) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403519221903) (lf 16577003528) (lf 131403519221903) (lf 131403519221903)) (node (lf 134154714497172) (lf 8191020979543525720078) (lf 134154714497172) (lf 134154714497172)) (lf 141304224719085)) (node (node (lf 1269787) (lf 136352529055856) (lf 1269787) (lf 1269787)) (node (lf 8120705081) (lf 891800691847618592) (lf 8120705081) (lf 8120705081)) (node (lf 64328745918533) (lf 140747421515796) (lf 64328745918533) (lf 64328745918533)) (lf 3260685)) (node (node (lf 86441664369572614550798358) (lf 136354877866086) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115557073053) (lf 16577790056) (lf 106115557073053) (lf 106115557073053)) (node (lf 68727060930605) (lf 1153009474127757344) (lf 68727060930605) (lf 68727060930605)) (lf 3342663))) (node (node (node (lf 1105927) (lf 13087703092) (lf 1105927) (lf 1105927)) (node (lf 11879653543) (lf 7084387488397454164012) (lf 11879653543) (lf 11879653543)) (node (lf 15503909063) (lf 81373255860236) (lf 15503909063) (lf 15503909063)) (node (lf 1040503) (lf 127558247841886) (lf 1040503) (lf 1040503))) (node (node (lf 86321931657363) (lf 878297596391964716) (lf 86321931657363) (lf 86321931657363)) (node (lf 105564995961000) (lf 9396215820) (lf 105564995961000) (lf 105564995961000)) (node (lf 6241869851) (lf 8191237152325639897102) (lf 6241869851) (lf 6241869851)) (lf 115457101795695841518534718)) (node (node (lf 8043618172539944263818) (lf 98966515908636) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8254890043) (lf 1466544) (lf 8254890043) (lf 8254890043)) (node (lf 1892455) (lf 103364428267546) (lf 1892455) (lf 1892455)) (lf 3162395)) (node (node (lf 7010483411371519295630) (lf 8412670144302153367576) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523358271) (lf 1112516666208354398) (lf 8523358271) (lf 8523358271)) (node (lf 62129856929895) (lf 14899609694) (lf 62129856929895) (lf 62129856929895)) (lf 3277149))) (node (node (node (lf 1122313) (lf 16644137080) (lf 1122313) (lf 1122313)) (node (lf 3959791651) (lf 9371900858127027437632) (lf 3959791651) (lf 3959791651)) (node (lf 1486246157188972610) (lf 87970325725196) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 9445854497302812360888) (lf 8707908159957497610334) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1677910035) (lf 1026927929504596020) (lf 1677910035) (lf 1677910035)) (node (lf 103916265447573) (lf 9530433550) (lf 103916265447573) (lf 103916265447573)) (node (lf 1567320846287667228) (lf 792718206744870932) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 70927023808577)) (node (node (lf 51129505521685) (lf 102266124582956) (lf 51129505521685) (lf 51129505521685)) (node (lf 33539064504365) (lf 1044938475629772860) (lf 33539064504365) (lf 33539064504365)) (node (lf 66528037642343) (lf 1062934181703286810) (lf 66528037642343) (lf 66528037642343)) (lf 3244331)) (node (node (lf 106113677910169) (lf 6420241642551826022428) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862567457) (lf 78074452492296) (lf 70922862567457) (lf 70922862567457)) (node (lf 62129856946281) (lf 8560181066288524214332) (lf 62129856946281) (lf 62129856946281)) (lf 3178861)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 11611218053) (lf 9297996768450533867548) (lf 11611218053) (lf 11611218053)) (node (lf 7121298999747529801888) (lf 846751502910849032) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 2023603) (lf 127556503011396) (lf 2023603) (lf 2023603))) (node (node (lf 94567463469188) (lf 878304192388087836) (lf 94567463469188) (lf 94567463469188)) (node (lf 15906218125) (lf 16576643123) (lf 15906218125) (lf 15906218125)) (node (lf 14430134419) (lf 122055186694156) (lf 14430134419) (lf 14430134419)) (lf 2072701)) (node (node (lf 84122774184073) (lf 116561319690324) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564839) (lf 882790197346467866) (lf 1564839) (lf 1564839)) (node (lf 6913040483) (lf 7305793440084505690132) (lf 6913040483) (lf 6913040483)) (lf 3318163)) (node (node (lf 846764701413228692) (lf 139650460008506) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115557187757) (lf 1112511167039520838) (lf 106115557187757) (lf 106115557187757)) (node (lf 909419) (lf 9445615759235775758368) (lf 909419) (lf 909419)) (lf 3522881))) (node (node (node (lf 1409392645) (lf 13087473688) (lf 1409392645) (lf 1409392645)) (node (lf 6912598055) (lf 9298275991627431346204) (lf 6912598055) (lf 6912598055)) (node (lf 1459212463387459588) (lf 1152996279988224008) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16980582645) (lf 129755660517446) (lf 16980582645) (lf 16980582645))) (node (node (lf 10134659219) (lf 86870747643934) (lf 10134659219) (lf 10134659219)) (node (lf 1071961176731410598) (lf 1044933528968298504) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1761367) (lf 87970459942926) (lf 1761367) (lf 1761367)) (lf 1153060609606975724)) (node (node (lf 10404368998033204142098) (lf 1135043458626453624) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12416622761) (lf 10738393120) (lf 12416622761) (lf 12416622761)) (node (lf 15906676963) (lf 8781695095570539806740) (lf 15906676963) (lf 15906676963)) (lf 3211535)) (node (node (lf 122606352326811) (lf 138555109113976) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100905971885) (lf 16577822828) (lf 139100905971885) (lf 139100905971885)) (node (lf 13429788193594314407980) (lf 9445777888822361391136) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3260747))) (node (node (node (lf 2617368583) (lf 13087801408) (lf 2617368583) (lf 2617368583)) (node (lf 128104984289447) (lf 1035922479812231212) (lf 128104984289447) (lf 128104984289447)) (node (lf 1908935) (lf 5903651734897633214476) (lf 1908935) (lf 1908935)) (node (lf 2089207) (lf 129757942218856) (lf 2089207) (lf 2089207))) (node (node (lf 86321931657349) (lf 1035935128222482476) (lf 86321931657349) (lf 86321931657349)) (node (lf 483379) (lf 1112511163147206668) (lf 483379) (lf 483379)) (node (lf 16846151899) (lf 8191246159524894654478) (lf 16846151899) (lf 16846151899)) (lf 140204578824415)) (node (node (lf 18143888236565) (lf 125354795368476) (lf 18143888236565) (lf 18143888236565)) (node (lf 105016045559963) (lf 135805256728680) (lf 105016045559963) (lf 105016045559963)) (node (lf 131407277777095) (lf 107762474844186) (lf 131407277777095) (lf 131407277777095)) (lf 3326235)) (node (node (lf 8191210140627843072142) (lf 1026904285441196056) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341855) (lf 1071984262649856104) (lf 8523341855) (lf 8523341855)) (node (lf 69826438324271) (lf 17181311104) (lf 69826438324271) (lf 69826438324271)) (lf 3211615))) (node (node (node (lf 1188972293469052932) (lf 17046790270) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1342130966965370924) (lf 1035944470044786772) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1794187) (lf 11812306956) (lf 1794187) (lf 1794187)) (node (lf 2056315) (lf 9445804952201567518828) (lf 2056315) (lf 2056315))) (node (node (lf 10268893331) (lf 1135014320561684532) (lf 10268893331) (lf 10268893331)) (node (lf 16443220149) (lf 1112516660839645198) (lf 16443220149) (lf 16443220149)) (node (lf 69825364418591) (lf 693635712649740308) (lf 69825364418591) (lf 69825364418591)) (lf 70926889525313)) (node (node (lf 33537050976269) (lf 136350985551916) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860077) (lf 1071960077420576828) (lf 68723570860077) (lf 68723570860077)) (node (lf 62129454227497) (lf 8781695098869074690074) (lf 62129454227497) (lf 62129454227497)) (lf 3391797)) (node (node (lf 10805813401) (lf 7822194192156302082076) (lf 10805813401) (lf 10805813401)) (node (lf 11806492703664705568800) (lf 9445372551661757775880) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13577380161132323242088) (lf 127555966140476) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3342701))))) (node (node (node (node (node (lf 548869) (lf 3309935) (lf 548869) (lf 548869)) (node (lf 319523) (lf 9371720694350722990108) (lf 319523) (lf 319523)) (node (lf 141300197744801) (lf 9445399573259522048008) (lf 141300197744801) (lf 141300197744801)) (node (lf 1007715) (lf 1062952873400959036) (lf 1007715) (lf 1007715))) (node (node (lf 756688309476966532) (lf 1134990678310223896) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7315365933) (lf 9150621013826612281444) (lf 7315365933) (lf 7315365933)) (node (lf 5302181903) (lf 846753701934104588) (lf 5302181903) (lf 5302181903)) (lf 8523833403)) (node (node (lf 14429642899) (lf 1135009370007896122) (lf 14429642899) (lf 14429642899)) (node (lf 417831) (lf 12013699092) (lf 417831) (lf 417831)) (node (lf 17114587351) (lf 720657310414012436) (lf 17114587351) (lf 17114587351)) (lf 17249067257)) (node (node (lf 88521223397517) (lf 105565196386356) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738221912093) (lf 16577495108) (lf 35738221912093) (lf 35738221912093)) (node (lf 16712016103) (lf 103364830920736) (lf 16712016103) (lf 16712016103)) (lf 3424567))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 15369412781) (lf 9150539909450900865052) (lf 15369412781) (lf 15369412781)) (node (lf 9445602263833815416992) (lf 108860778528776) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1859763) (lf 1062957271447470148) (lf 1859763) (lf 1859763))) (node (node (lf 1216014783430647814) (lf 107212853608476) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 4228243471) (lf 693629112828510216) (lf 4228243471) (lf 4228243471)) (node (lf 64327672045637) (lf 1044912086343974924) (lf 64327672045637) (lf 64327672045637)) (lf 70926889361469)) (node (node (lf 101715631349897) (lf 1035953271707844708) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023575) (lf 999897533902471194) (lf 2023575) (lf 2023575)) (node (lf 15772475619) (lf 8560181044298291658772) (lf 15772475619) (lf 15772475619)) (lf 3211529)) (node (node (lf 18144022454287) (lf 14227996756) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100906021045) (lf 2023516) (lf 139100906021045) (lf 139100906021045)) (node (lf 16040943843) (lf 122056528871456) (lf 16040943843) (lf 16040943843)) (lf 3260741))) (node (node (node (lf 1122437) (lf 11275427880) (lf 1122437) (lf 1122437)) (node (lf 11745419399) (lf 9150611973642008690728) (lf 11745419399) (lf 11745419399)) (node (lf 15369543813) (lf 9445372553860781031436) (lf 15369543813) (lf 15369543813)) (node (lf 16980549845) (lf 8781695123058330501190) (lf 16980549845) (lf 16980549845))) (node (node (lf 1220629) (lf 954870334661230632) (lf 1220629) (lf 1220629)) (node (lf 106114751783085) (lf 1112473779751305228) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108007568553951382) (lf 882802293517877262) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1153060609204256956)) (node (node (lf 120407194837147) (lf 105563317338136) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711688377) (lf 1044923081459916832) (lf 16711688377) (lf 16711688377)) (node (lf 16443580645) (lf 720660608948895770) (lf 16443580645) (lf 16443580645)) (lf 3473683)) (node (node (lf 87421577519247) (lf 9150287705672744402968) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808194401697948) (lf 17180917811) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 139104127590573) (lf 107763951435844) (lf 139104127590573) (lf 139104127590573)) (lf 3359063))) (node (node (node (lf 13355786375) (lf 15301959780) (lf 13355786375) (lf 13355786375)) (node (lf 15637881001) (lf 7084387492795500675124) (lf 15637881001) (lf 15637881001)) (node (lf 1908873) (lf 84671790792716) (lf 1908873) (lf 1908873)) (node (lf 113643749955258445950943288) (lf 140753461313646) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 117110136348821) (lf 1035935128356700206) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466531) (lf 1071955127001006092) (lf 1466531) (lf 1466531)) (node (lf 68725718605909) (lf 129751902421006) (lf 68725718605909) (lf 68725718605909)) (lf 9445881518900173848766)) (node (node (lf 33537051025429) (lf 139648446742556) (lf 33537051025429) (lf 33537051025429)) (node (lf 1126003273486450842) (lf 12617441340) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9076843046387410583718) (lf 10335518746) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375401)) (node (node (lf 1297054836638056472) (lf 6346436651858344083484) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 12819325103) (lf 1153057309863182440) (lf 12819325103) (lf 12819325103)) (node (lf 131407411994799) (lf 882808887232200764) (lf 131407411994799) (lf 131407411994799)) (lf 3391845)))) (node (node (node (node (lf 286739) (lf 3391859) (lf 286739) (lf 286739)) (node (lf 11611218083) (lf 6862999529118679597084) (lf 11611218083) (lf 11611218083)) (node (lf 106115557105825) (lf 87970057289736) (lf 106115557105825) (lf 106115557105825)) (node (lf 2056437) (lf 8781695117560772362300) (lf 2056437) (lf 2056437))) (node (node (lf 1155085) (lf 878294296783290396) (lf 1155085) (lf 1155085)) (node (lf 11879686285) (lf 1144040757645934694) (lf 11879686285) (lf 11879686285)) (node (lf 5839167571) (lf 8560172032700990390284) (lf 5839167571) (lf 5839167571)) (lf 16980598971)) (node (node (lf 1253401) (lf 1035935129564659776) (lf 1253401) (lf 1253401)) (node (lf 1564857) (lf 1044916484390150164) (lf 1564857) (lf 1564857)) (node (lf 140202699579551) (lf 96766956109844) (lf 140202699579551) (lf 140202699579551)) (lf 17249050817)) (node (node (lf 103914386186381) (lf 139650057355316) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570810925) (lf 1153057307447263300) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638241449) (lf 8781496943784004911136) (lf 15638241449) (lf 15638241449)) (lf 3522875))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 1026919682362589316) (lf 9150611967044938924060) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 811075) (lf 127552476479496) (lf 811075) (lf 811075)) (node (lf 8121131109) (lf 9445777908613570691140) (lf 8121131109) (lf 8121131109))) (node (node (lf 86871016292486) (lf 1135014318951071772) (lf 86871016292486) (lf 86871016292486)) (node (lf 131403519221927) (lf 891787497708085256) (lf 131403519221927) (lf 131403519221927)) (node (lf 134704470204565) (lf 9445795892225754628108) (lf 134704470204565) (lf 134704470204565)) (lf 141304224768237)) (node (node (lf 828746454143238280) (lf 126456924340326) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8120639541) (lf 846764698862321696) (lf 8120639541) (lf 8120639541)) (node (lf 57731139264581) (lf 127553281785876) (lf 57731139264581) (lf 57731139264581)) (lf 3178765)) (node (node (lf 52229017165839) (lf 15301738596) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557138605) (lf 15570108467) (lf 106115557138605) (lf 106115557138605)) (node (lf 68726792478821) (lf 140748226822176) (lf 68726792478821) (lf 68726792478821)) (lf 3211591))) (node (node (node (lf 1220741) (lf 11678081070) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 6862999537914772619308) (lf 1384489) (lf 1384489)) (node (lf 12027664488512300269574) (lf 6936642381429482881036) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443416757) (lf 15838576732) (lf 16443416757) (lf 16443416757))) (node (node (lf 83417800140907063963435012) (lf 1116999921246863400) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 864788446912544936) (lf 1112497969007476748) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6376104027) (lf 846754801445732366) (lf 6376104027) (lf 6376104027)) (lf 115457138711704186634747998)) (node (node (lf 120409073901723) (lf 86871887822876) (lf 120409073901723) (lf 120409073901723)) (node (lf 9150449853405299277976) (lf 1071944679626792992) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15906676933) (lf 999895884635029530) (lf 15906676933) (lf 15906676933)) (lf 3277077)) (node (node (lf 122608365592731) (lf 756688307798474776) (lf 122608365592731) (lf 122608365592731)) (node (lf 1564735) (lf 135805256138844) (lf 1564735) (lf 1564735)) (node (lf 1135037413930598572) (lf 1153029268558577732) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3178845))) (node (node (node (lf 13355901063) (lf 1138800) (lf 13355901063) (lf 13355901063)) (node (lf 8560118009301034123400) (lf 9150611983537613340730) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 745539) (lf 792721504742932492) (lf 745539) (lf 745539)) (node (lf 136905641238713) (lf 1153049056546455644) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7822230218758660702340) (lf 1135014320159031342) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025198314593337364) (lf 1112477078420455438) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1567303803656110108) (lf 1152999578523107342) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 70927023841393)) (node (node (lf 51131384569883) (lf 126455112319016) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222026797) (lf 135802303250492) (lf 35738222026797) (lf 35738222026797)) (node (lf 62129454243941) (lf 130852219371546) (lf 62129454243941) (lf 62129454243941)) (lf 3522857)) (node (node (lf 88521357631641) (lf 756690506821730332) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325167) (lf 76974940848136) (lf 17114325167) (lf 17114325167)) (node (lf 131407344877742) (lf 108864268189756) (lf 131407344877742) (lf 131407344877742)) (lf 3424615)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 15369347235) (lf 8412553052910864777244) (lf 15369347235) (lf 15369347235)) (node (lf 141300197695665) (lf 11812274184) (lf 141300197695665) (lf 141300197695665)) (node (lf 2056439) (lf 8781541999571487998020) (lf 2056439) (lf 2056439))) (node (node (lf 1206988891270258692) (lf 810733704162213916) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 130304007577741) (lf 135798813253640) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698586323) (lf 891789698207891468) (lf 14698586323) (lf 14698586323)) (lf 16846250171)) (node (node (lf 31338296188937) (lf 1135012668542779456) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564851) (lf 1071938082557026324) (lf 1564851) (lf 1564851)) (node (lf 17248805025) (lf 846758099980615700) (lf 17248805025) (lf 17248805025)) (lf 3195139)) (node (node (lf 103914386137229) (lf 12483166266) (lf 103914386137229) (lf 103914386137229)) (node (lf 95509714816837451367415836) (lf 16577511494) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7449976939) (lf 8560172043696106668064) (lf 7449976939) (lf 7449976939)) (lf 3375425))) (node (node (node (lf 872488965) (lf 3539327) (lf 872488965) (lf 872488965)) (node (lf 2751782947) (lf 9150620974244193681436) (lf 2751782947) (lf 2751782947)) (node (lf 1859779) (lf 1044909887320719368) (lf 1859779) (lf 1859779)) (node (lf 8389566549) (lf 13288308806) (lf 8389566549) (lf 8389566549))) (node (node (lf 1204243) (lf 783713205909569566) (lf 1204243) (lf 1204243)) (node (lf 131403384938639) (lf 74772965122056) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098995421161226388) (lf 84671925010446) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 141304224719037)) (node (node (lf 32437673631771) (lf 138551552344176) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825541145) (lf 1112497970349654048) (lf 3825541145) (lf 3825541145)) (node (lf 13134604257418583777378) (lf 1044916484390486036) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3293453)) (node (node (lf 88521357615255) (lf 16643981424) (lf 88521357615255) (lf 88521357615255)) (node (lf 139101174472877) (lf 15838576691) (lf 139101174472877) (lf 139101174472877)) (node (lf 68726792429613) (lf 8560289137286418513952) (lf 68726792429613) (lf 68726792429613)) (lf 3162443))) (node (node (node (lf 1006706695) (lf 12483387450) (lf 1006706695) (lf 1006706695)) (node (lf 11342766217) (lf 9297996777246626889772) (lf 11342766217) (lf 11342766217)) (node (lf 15503777927) (lf 666609716838957068) (lf 15503777927) (lf 15503777927)) (node (lf 974951) (lf 129757271130206) (lf 974951) (lf 974951))) (node (node (lf 99516071190675) (lf 878304193461829676) (lf 99516071190675) (lf 99516071190675)) (node (lf 105564995944616) (lf 16577036300) (lf 105564995944616) (lf 105564995944616)) (node (lf 8255168603) (lf 8560172033800502018062) (lf 8255168603) (lf 8255168603)) (lf 141304358985967)) (node (node (lf 8043618171440365453450) (lf 102265050841116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228341787) (lf 1441911) (lf 4228341787) (lf 4228341787)) (node (lf 61029942616135) (lf 846761398515499034) (lf 61029942616135) (lf 61029942616135)) (lf 3195163)) (node (node (lf 8191075032088930599054) (lf 8486457120597125791768) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228341791) (lf 1062977062656868403) (lf 4228341791) (lf 4228341791)) (node (lf 69826572574823) (lf 15570698344) (lf 69826572574823) (lf 69826572574823)) (lf 3293533))) (node (node (node (lf 1188963496369373188) (lf 16644595832) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3959808035) (lf 1116998268758130752) (lf 3959808035) (lf 3959808035)) (node (lf 1794243) (lf 720652912367501324) (lf 1794243) (lf 1794243)) (node (lf 1153058410315284664) (lf 8781695136252470034526) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2080579607) (lf 1035935128759353396) (lf 2080579607) (lf 2080579607)) (node (lf 12416622741) (lf 16577052686) (lf 12416622741) (lf 12416622741)) (node (lf 1826911) (lf 6936669407425293664276) (lf 1826911) (lf 1826911)) (lf 70927023743041)) (node (node (lf 33537319477261) (lf 105564659515436) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064504349) (lf 1112516663926652988) (lf 33539064504349) (lf 33539064504349)) (node (lf 62129454243881) (lf 1153006175592874010) (lf 62129454243881) (lf 62129454243881)) (lf 3309867)) (node (node (lf 10805829785) (lf 6641602571436743295004) (lf 10805829785) (lf 10805829785)) (node (lf 70922862534689) (lf 639585920051429384) (lf 70922862534689) (lf 70922862534689)) (node (lf 70926084202605) (lf 8781541995173441486908) (lf 70926084202605) (lf 70926084202605)) (lf 3195245)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 15369347241) (lf 9371783744745506291740) (lf 15369347241) (lf 15369347241)) (node (lf 9445602264933595545776) (lf 8560136001704948105224) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2056419) (lf 129755526299716) (lf 2056419) (lf 2056419))) (node (node (lf 94568470126730) (lf 864776899690758172) (lf 94568470126730) (lf 94568470126730)) (node (lf 130304812884109) (lf 135805256138803) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698569875) (lf 127552744914956) (lf 14698569875) (lf 14698569875)) (lf 70926889607261)) (node (node (lf 88520954929289) (lf 1117009268907638868) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564823) (lf 891797393312735258) (lf 1564823) (lf 1564823)) (node (lf 7181475939) (lf 107762072190996) (lf 7181475939) (lf 7181475939)) (lf 3326211)) (node (node (lf 846764701413228684) (lf 12885819456) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115557187741) (lf 1112516664597741638) (lf 106115557187741) (lf 106115557187741)) (node (lf 1007723) (lf 108862389141536) (lf 1007723) (lf 1007723)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 10470121500) (lf 4630618117) (lf 4630618117)) (node (lf 11745435815) (lf 9372080982320913285148) (lf 11745435815) (lf 11745435815)) (node (lf 1459221259480481796) (lf 8707908112678497615880) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712114405) (lf 130855172161606) (lf 16712114405) (lf 16712114405))) (node (node (lf 10403094675) (lf 107212987826206) (lf 10403094675) (lf 10403094675)) (node (lf 1071953480082833550) (lf 1112516660436992008) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12618104422856248672278) (lf 720654011879129102) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9445872513900345131196)) (node (node (lf 10404369013426501156891) (lf 1144050657881211000) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12416622745) (lf 16577200160) (lf 12416622745) (lf 12416622745)) (node (lf 15369789637) (lf 9445777882225291624468) (lf 15369789637) (lf 15369789637)) (lf 3244303)) (node (node (lf 88521357582479) (lf 139654620758136) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100905971869) (lf 15972810803) (lf 139100905971869) (lf 139100905971869)) (node (lf 13429788191944845590572) (lf 9445795903220870905888) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3293515))) (node (node (node (lf 4764852231) (lf 14228217940) (lf 4764852231) (lf 4764852231)) (node (lf 12416589993) (lf 9150620983040286703660) (lf 12416589993) (lf 12416589993)) (node (lf 1630345) (lf 792718206208000012) (lf 1630345) (lf 1630345)) (node (lf 2023655) (lf 130857453863016) (lf 2023655) (lf 2023655))) (node (node (lf 99516339658901) (lf 107213927350316) (lf 99516339658901) (lf 99516339658901)) (node (lf 417827) (lf 1044933529236733964) (lf 417827) (lf 417827)) (node (lf 14967070875) (lf 8560181040999756775438) (lf 14967070875) (lf 14967070875)) (lf 140203773386943)) (node (node (lf 18143888236557) (lf 126454307012636) (lf 18143888236557) (lf 18143888236557)) (node (lf 138001394393243) (lf 135805659381870) (lf 138001394393243) (lf 138001394393243)) (node (lf 131407277777063) (lf 882790195534528538) (lf 131407277777063) (lf 131407277777063)) (lf 3440927)) (node (node (lf 8191210140077751713934) (lf 9150611964845915668504) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575611) (lf 1112519965414375528) (lf 12953575611) (lf 12953575611)) (node (lf 110621361578709332567834702) (lf 127555160834140) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3277151))) (node (node (node (lf 10268778631) (lf 17047249022) (lf 10268778631) (lf 10268778631)) (node (lf 1342130966965354530) (lf 1135023662652325972) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1925259) (lf 96766419238924) (lf 1925259) (lf 1925259)) (lf 8523849851)) (node (node (lf 10671562903) (lf 1144021519816441908) (lf 10671562903) (lf 10671562903)) (node (lf 134702859460757) (lf 846758097833058324) (lf 134702859460757) (lf 134702859460757)) (node (lf 12913148743045081579550) (lf 9445426601454356086804) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 70926621089857)) (node (node (lf 51129237020685) (lf 138550008840236) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860061) (lf 1112519962461585468) (lf 68723570860061) (lf 68723570860061)) (node (lf 66527500738601) (lf 11812470816) (lf 66527500738601) (lf 66527500738601)) (lf 3424565)) (node (node (lf 12953329821) (lf 8412490002516081475612) (lf 12953329821) (lf 12953329821)) (node (lf 106115691421873) (lf 5903624711100845686792) (lf 106115691421873) (lf 106115691421873)) (node (lf 1657395039200723048) (lf 129754989428796) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3162479))))))
set_option maxRecDepth 524288 in
private def p31083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x203c3054fbd804a08b27ddc023015d3ee615181a5016501f601f85331d6d01ee03e800100f53ede18f841c9dd303fc7744fb58e6a1d940f64fb381a61d3640b874c991300f40208c889f6302e40a047558eaa20943d04faf847e0af21b1c2e506c53d163308f449f5b16a42d3862a8167022c0594fab845e0bdc1944fa9806212027d3c10f01d53e96308861f0d893e8e36c85f09f431a3c1b14791886e18aa3b8c3950ee220943c84f4d88d63d327cfc04b01353e760308ed29f370a0c77747398f2a1ce27ccc10f00ed1d9640287648fa3209c3e844c98cc213227cbc35313353e560bd84f09f27022c03080ae9f2302fc26f81529f1f00dc0494f8d8cc219742884f8b8632189c2b24f8981221cbc3988825104e1d54393813d001201e27c3c03700f13e160af8f7501723d223acc8050eb11ac635886b70c553e0e7bb80929f030a341664f7f8d560a2c0c185bd1efb3a4404a4f7b8b7a10663fd87d6880f101c20c83289ef30ba417380349eef3a442de4f43807e3d0a7bac03d02e202427b9c1bf03820ca27b8c23b1cfd3dbe01e80971d2216ea3fdc7e10ff53db61a481309ed7041c26347838cba0fac3c146e58cba1b921b0c2e507460c0c1b0804f042a3da605f80349ecf19fc32a86ef0bb61b427b2c2e301be0cfc1814f5d811a0b947ae4f63854a0ff27b0c0770e771cec41287249ebf3c8c43a47c18f8211d27aec3e906c122de1f2841e8cef196c33b48b5916a22da25dc65b09753c9639980790e53205c394467b8cb619ea45cc2bb049217b245ac8b504e222e2417cf25105d1fde41387f69eb71bac79b8eab8cb63aaa79fc08d01163cfa7acc34d1d553d5e0cd888a86b70b7409b835a9eab0b741ad4831906220ba7a9c65b069619d27a8c4d9036204f27a7c31f08493d3605c813c9e971cf43d1c8270f453d2609e8f479d2a1cba7a1cf43012112ee2c884ba9e8b12542644f43887a3d0639c87950f553cfe1f682bb06460752416c7b1102e1cfa3cec79d0f3e20b279ec84303c620ea3bfc81f0efd1e2e418878a9e770fb415d4cf982da33e277dc08d074e3bea79cc64901e13cde42d88750dea21f279ac2410acd3cce11085ca9e630f8479845398a7218aa798c23f05920aea797c65b0b1a19d2796c23f05853b8e31086c09d470fbc2f747c78ca618c4747866b1e4a1f1a3afc25106163a8c3b341b5836a0c2c771875e9e57060463448c387d6230a177c2db05dd3ca632e86890dc11f0e41587c29e4f227c37f88a4917b0b8c1d9833b0c920c0a45dc8bb0dfe22f2792c83110313c6e19c86531e353c8e43c86fb10b51db6406876c9e43023404589258a16075a461c08d05ca1a541b441df81f203dc49281df11853c7e3cd881d903e207278ec6450d811fc604682e50fe13c6e129866b1e331db440688209e2f0b8c19d830283b71df440d41d783ae0c7c0ed4f1582d23172789c731104e1d8a0efc3f103bd33de67b816d1a2d3c4632486c08e431c843ce47f187be0d820efc08d0116042c0ef47cb8f9620343f84f0f8cb6190c1a086749e1b14842b3477d90561df23c1c6950dc91c8e391878306151dae40f876a8fd720c43f5475182320c2c7518750901720344054f0b8c460ca2784c2af0651143e0b6815f1a0d077e28781de86cb0b941b24f0785ca197434a862a9b8f372c3518dc686cb1a541b24f058fd620c43b34f03851216642de42c18d121b8a15fc2bf063a0b02780c103025d3bfe105824c9dfb1e9c3a7c8050e9d1b1e17283630c2e0ca2361c6c70c1e1b0a77dc2e50d1e0d9a77cc65b0c7e3b6a77bc2e506c12a4632d8a909dab191c36243fd87a60ff41858ea30f2d2a4e32d8ed4884f197c12285290ac904ce3078621096904ae09983130255108e213830f08452a461a586410cf129de53b8a910de22a4a77ac64b0aa53bce38483e50dc93bc61a4826e9ddf012c766419183223baa776c0e11dd70224024809a838b04c40e283289dd30d140fa8130882f105c2028328813b022414e804b01393b9e3fc87a5902e1e92772c3470cf53b8e40f87869dc3196c25d4edf8112013404e44bb869619ea259c4b30c2612ea76ec60f0c4212c276dc34b0cf13b6607284b69daf0d3433d4ed5869a19e2769c08b01613b4612485210ac93b3e31f86729d9b022404e4ecb904a1dc2764c4290a6600ec21f4ec79c061aac7294ec5851e0272761c1830d560254760c4f11d7f1cd475ec8050fa93aee0d3877780be121c052471d8e3a1dda75cc5a109013ade21f871b8e361e9275ac1fd02613ace2968eb18b42172a3b9c8270ee53abe26f84809d5b016403c4eab8c7a19da754c4bf0c161f24753c82b101d1c6e38d873301251eb641287ac9d4b16642dd4ea390621e0a750c771104a1cba74fc05f014d3a7601f809281bb0fc434480dc88db11b413d4e9b8e5e3a66412873a9d2f047c1944e95904a1d52749c757104e1cf2748c7fb0fc21cda747c48f097d037632e850b0e061b9206ac0d501ba00d2746c65f04820ca21b2c3eb06d1088e1f5869506c9084e109822300692a3632e85eb149b09242b54a4b949a2a342be8a4a949b15bc2b98a4c9d1709042b24e898482162422a85669d0f15bc28e85369d0b09ac12e83289d0701bc22c4e81865a0db41fc4e7f8a3a156a10ec20f043a00d2332c6530cc9274e196833313a5) (ReplayFast.packedGroup 6 0x1ec43e95097805203aa84ac7390f81424e2ce8786a12314b421f508f8f0e1f72846c4310901422e2458e8ea11315cc228506f891641ba843c3410ced421606084a09fe33fc418140f388a220b474f40ed81e6006c07645c38b861202841c4e10c55420675b82b5016207040df8f731d0a105416a507f8fda1f6c29b507d837240a283dc04f045a00bc075507987ce1e7a83bcfd3012141d62d090738522172a838c17f09523d0a837c1b1014941b625480d0a0d71ad431548178e6e1cbc38e8e99102d41a6254843ca0cf0a4476c50658d3a1722831c72f012d4186029854f089115061f586950dd114e62a0853888db11b4747505f891a0aa4747505d9d4209ea82dcf73015e02cc03482b10651416605780690651415e24a84c6a0ab1d6423a427584ea0502829c4d502813b66023826105a23fb416b82af1d2e3b62828c4cf09dd3a5e0938e96a09f1ce4048504d8f5a1e82825c20b058541262a285ca9fcb3f943d750478c8e1b02822c7ad0e490a3e025828f013140ce0209032a08702e40b4813ca08304140848034a07f3a64052503d8eb21d04052503b8b5e13ca81cc6930c5540de3e784eea06b3fac04350338b763b9c809503184c60b5a817c04d013540b63698795106540ae2be8078a0530614800478d87f61e343cc502785620d8a812c4cf0f81408e1058034a043135409f501f895a18aa80ec41b05a9406e0bf803d012d40660288448a02f11cc2784e7f830a39fa80ac53f0aa218aa809c4a908813ffe0278ffea023201c2f0500d9d2a1354806813ca01f133c3a3500d80221d1a7d8c4d51f61402e2ab8450a0131144803c5e1200b201c3d95003808e09840435001817e054a7f9c4031fe53f2601b80909f430ad47694f719d0a0b527a4c05701493b667f980869d8b046c09183289d6f0ad40594e8f80ae029a740c06d016939fe05f80ea90571a541f58362905306c47a888278012029212dc25b04d20ca2412c06d015d207e02b872f1d32029a40bc0a7001609ea3afc0370ebd071607f81c4902b00fc75b4813807a3d2203ec42900f920460bd8fc8901f195c7b8450f82ca143a406c64f1db11ffe0448ec48fcb195c73f455b8cae156a21ec429087911062148440887710a421d443f885210fa25fc659097d19a632c8e8e8ca7194c33446678ca6199a335c6530cd51b4e32a86d28d9f195436746d58caa1b52368c6550da11136215844c88a710ac229445188561142176c2db05d90bc616d82f0889f10ac22747b987a23a023cfc2e51f411e3e3cf878e8edf1e7c3b74795903e1ee2185c81f06151c7e3ca871e8ef31e543bc475d8f2a1d723a2c7950e891e1e4138786802b209c00a47178fca1c5a3e2c7e50f891fa640687e88fcf20ac40747e1905620a23edc82b0fcd1e36415878c8f271f843c94719902e1c623d8c8170f611d1e41287468e2b209438a47bf904a1ffa3dec8250fb5182e40a860a8f77204c30547b99022182a23ac7bd08e91ede3dd84748f0f1ee423a47498f7e11d23a3c7b708e90c2e3c3830a81771d1c05d47178e9202ea00ac71700291c7e38f80148e331c6400a47158e2a00527c5c08d0116075a7b5c18701353a7e2438e9e9eb3196c7ac4f6787b63d9a79ac65f1e693cbe24e8f6a858319741604f0d86963cba77cc65f1e193bce32e8ef29daf196c76b4ecf8cb63b3a772c65b1dc93b6e32d8eda9da3197c7684155811a05520a8c08d02a1055e046815682b302340ac44598866116205ac08b01693a0e2198e828dc3197437049d3866a274a1b4c2e506d10d9e17283668dd3197437446e38cba1b8a0a9c08d02a5128621a84a0813f022404f40998112026233cc65b0cf119d632d86748ce7196c33946e78cba1b9a062c2e901890c0e17183028acf197c2b34a4d8cbe29322b5c65f0ad5158e32f85629d17197c74545658cbe15922b4c65f0ad114ae21b852a889310c42244e898cc23a22057c08b015d026e044809a898b198426244c78cc2131a265c6610995187630e8f8a900b163477c47df900a1f7a7a4c16501723d2404b4fff8652048c17b80e89ffb1e8c3934ffb849e14b41164eff855a3bfa7fcc2ad0651201e3f088069edf16641448f6e9fef1b2c2f14ff5856a17ba7f4c1211fd13fce20a8fea9fe3013c1164fef80be10ac393873d0f5e01dc03c80a5014e113c07c83d904721d7a7f5c0631fd53fb620182b305a93fae03283289fd33fa4075475f9f0e01dc19b875e9fd3008c0434f059e0a09427f3cee70b751cb63ca872c9fcb1cc40484fe38d5613c2753c0591f0d1e16185860b1d4e1e12119c267065108ae119801d045502c6045806b056e02c27f0c6450d893f7e24b84e49fbb071c194478986161e7c3c44757904e1d5a7edc02f01dd3f661a1841c9faf0a841194fbb8116137c0e68fba9fab350c6388c6102c6321a6a1cd4302be05e46ab4d439b1205b46a14fd38e4e1cc641387309bdb379c3518dec9f2302347c8422385ca088a3eac7d5100a1e9a7ddcfbb02a53f4634986e49f9f1aac2de4f89806e3e227e6c061008a021a7cfc6db057217c26a3c0891f3d317662e817702c205ec6344c5d9a8e060c0b78c5c9a8f31dc0b58d469f971a9c7274fc988d61a9c2784fc7803600bc11647ef903e1fba7e2c141001e09fa7e1c265024a021a7e0c67106513efe3388712901f)) (q (ReplayFast.packedGroup 6 0x46aa52ac057230e01e2527c9f9149e0e0c52a4a53a42e296c529836d14ad485e90b8a5506f2294290bc373070a293a7b0c0571ec2029a90ac96d0b0226ba414ce951d32122c41452138a6610fa908cf41012d42ee01f90baa41f08bc3088302a41b158422c520b820a00d2051c05701450ff611c83fca413017c24380aaa40f28044ff92058b622812901c47b0b9144c63199130a403207440451ff8af228d238dc03f0e3610f28fec47b23f7197c32e85eca3f3015c03c51f7809e03a28fac0bd01d120562148814a3e711dc23e831b00e63de2858d0b11ea33a4c7a851f18b063be28a9c04f01da03ac1719152a07f1cbc049432d80ae40fc39742f1872e0e5419682f0a3df07347c94827904e04f28f6c17f239247ae75f84eea3d3017c22851e787da0af288ac15d2229479601f9188a3c73af427a50e9839a43a401380aea3c3010c88e51df9eee025a8eec40f05a5476e02f844e9f633ec4069837909e5410e26a9042a3b310f48ebc7d509dd47560e591d3838e441a8e8c1b9015d473e0dc8f92a39b00dc02b8e8f014a3e1c03b83d901ee08e43af51cb8b3209fa8e4c03d02fe02428e3c059089d40ee0b68f4d807e02423a5c429007e12a40bf80910e5e1ccc39a87470f4a3af481d844081a304540ae80b901a21d2c74c8e951e9947161278f86a3871b9c370830f0c1e19da76dc5911db5470631786649de709242b245078d12141c77951bf89be0552346c0351ef2090c194468b8d161a3424043db87b61b428dec017004a08c28ddc2b92373070405951b78d121c0c35e51b58c6619aa8d9c1ff076210828d8c06d1da546be33f86d087f71bc41ea83faa35b0efc7b246538df60cd43298f1f07f546ae2d085cca3531a2437251a7899e13c28aac1b109b2455405247c38e661cc43d287c3087d45be215916ea34b1b642f951a387e21ba28d0ce9b225d467e25090a0a33b0154057519b8b2a1a742e651978e8e1fd42de47ff80961ffa103c207047a09ea104c209040e465a3e1c0590e4e1ebc03b807908a20cdc3e151998b42172289ec059099e44f288fd11f2001465e12887698ed214da8cac47b0b951da63ed8768a32701a420b51918cce3c7c1fc50b9807242e28c7c4af203d46360c59000a31700dc8c4c1790121461e81f8724a30b05b426a84ee82731dcc398859905121e1c04a80930272001413f518388ea3af42765181830a06f4800517f8cb6164a850c5d10b961a2c850517d84c60a4416b517b8e321cca8bcc1c3015d45de31285aaa2eb0a8c05951739d36417a8b8c1a7014945be7ee8597227d45b602c9077806e41da3e4c54f0f9145ae8428faca2d300dc8b3c5bb1d22024a8b2c4d50f0d458e0e18eb6a2c3122c0d780a8a2bf0cfc096515d9d321dda8adc4df03b945662d085f0a2af1e847d351558e8a1f027a5c03b090e3d247a5843e9f2307347c85153817a0ca2808d0110e91454682a8140a11f0d8c34b848089ff423c27f514f821e03ba8a6c24f05a1424e2429092a2971cb403c514983a202ba8a3c02301dd45163d1843ea28714843155137a26e04f229dc4dd09b614ea8a0c5990e8d44fe3d887b69f4f00ec21e8fa700ed44f626984d10076113c03b80f922793e9e2518fa6a27b10f421f844f08a2129c28e8ea8a27716643c34a0b857e282a89cc59904f5431e0ab90c702a544de007827aa26b12a483487d520a144ce35184f4a2630cbc333512f85523a7a896c323057944ae2ce8280a2531e9c3d5874f0e5a44a40684ffd808201647fe5129801201da893c71f0f5610fa892c0b921c50fae34a83eb0dc5448e1f982d4a243015c0208ffda1723ff4834511f87d2055a834c04120d1447614b8ecca1af06bc86b511b89c6138429d50e9839a137c05780b30902008c15890e902b114ee29d854b0c55446675e8474a22f414486787450fb13d3602b8f4ca22b00e402b90b90e4e1c943ab8e991e99444e2bb85baa2231524117510f8e664436251910b8f4a10f2883c0611ff2096c88351098e72025a883c1251f99441608584caa2071cc47ba510189b243fe2448746a1e7018487990f69ff302bc7fc8ed2a1fb0cfc18150fba152025a87cc2b705720ca287bc061200543d60e881d3065143ce0578ed3024a04747fcc3ed1ff143c624e84c8a1df0a8c76950ed817e055a875c48102ae43a634b8362a1cf1c9c3988fc88983030426084a08f1f1e3c30550e5861e0762871c1a909b204f283bc17120ee42e2870c06900d60ca2805c05309c6138480a84489fbb12148054f0583963f723e2c7c50f751f26148822a8f8708ec782880e897f123c25f84ab0f861f2286fc4d5034e40f409e50dd804a08ba86dc599051209fc7508094a1b310cc75c50d7a19e079c86ac7650e81434e0388328a19f122c86750d1825625127a6c1a71e9a0292867c1af0149433602f8487034e057c865c0a51d360242864c5a11d5f023475750c787d21e7a862c54f20e9430e144807ca1830cfc09850bf80ae01da85ec03f0a6642ee8548090a173045403b50b788a220b405250b58086026a3c2c35706b21e12859cf412025421e3219086a163122c0d880a8a15f03a432780eaa15b070c7c950ab812642a67a0843ea14f1cf4852c7310125428e2d290a18b4618aa84fc0b902ca3d4284ec229045a1534181509b88a20a8c2aa85eea133) (ReplayFast.packedGroup 6 0xa8c16a8dc084ef0bfc329883f0f32212c1dd82271076086c423833709fa145c5b380190042021c60d8037012e1cbc4148e9920be37ec7008b6507fa215c1ab835907f61ccc394805710720cec3c684491bca1b5415282771b821c5414880f50ebe42f46ff46d5909e0b1c289841e87f720ec18786df10fa1b5441b872107f60f8c1f08843109e03dc1528fa887f721f442d83fb10f23d6c1fc43fb811a02241fd81e1033d0ff641d8337011a230c3f88efb1eba3bdc1f3887d10b621e479e8843109e1bc407b83fc8a2f0bfc1a9885711861fc477d8f5d10fa216c43c8f3d1086195443186f103622ce45e3851717511e6614282890ca620fc17f883b0a923704142828905fe20ec329883f0a9237fc141847f209237f423f90490b9a21bc2e587990c92088419d8679108e160443a479988fe3ccc16b454985e60bec1df83b1074a0bf443c885b10ae1a0c19983d111160fe43cc87e10d5a18b431a863710ea219c42f86790a9212ca445c6eb250513f6329808d09fa0a0c14482851ada355445a82fd05e635c433b883f10ea0efc1d88f2290c720ec199808d06e6215c4618f5d1dee0f9c43e8f3d1086213c37880f71ec51e3632780e71e2d13f60468653107e212c1dd8089033e07fc329883f011a02241dd819f1ace355442d878d10f21a9c1b98d7110ae07cc28b88c31dee0d9c4218d6910fa0c7c31084fd098e218a3c6c653107e023404483bb03420bdc324808d0ca620fc1dd8089033e146433b8d710d821a2479b465385fe023400c802902b622ec9448d6702fe060c67d8d55215e222c17a883b10960ef41d783a310f2194c42d88570cee0ccc1e886830dd61e347aa528982da4a3c0b59288918322ec6a2816d1b4922ee0af81791acd194e42d8879109621d431683a30ca60f4442b450f8a1e33ec0b88d44916b11fc449c6b90b99222e14288ba85ff22d406f808d0112222c63382ff2526351217fc1f705fd222e17f808911164a440fb8c7491170bfc046808b01fe07840ea88b501be0fb41f8888b02be20fa445c47f0112022c6228c9b02c6224c15485f119450bfe45a80df0112022c460929505fe31140d3888b02c20bec64242ffa52a0bfc46088b501be022c0af928d11164a1c2898ce119d64a6445686a7252d4a6645a80df01163bec44d8353252f0bec666529585fe230445a808918ea4a5c0b59294a52f0bfc46088b501be022c44592870a2636946d79297115a1a9c94a5297916a037c77d889b06a64a5617d8d86918302340448c6705fe351445a80df118235540bb883ea527359c0bc883e91830bec45a42ff916a037c046808905fe319c6b3883f030622ee17d8d5485ff22d4044929119364a4c0b78c8505fe022c622833f0a3214541008ca50cee32740d888bb11814a4e45a80df107d4a4645a80df107e05ac0b6928985f637e245ac08d252233ec94488b51ace05fc41f5291a51222d441f928f82ca05b4695528d82be069c4455285811a02249425289811a02240fe819aa50f4a1c65e81a919c54a1e0d881a71b4d22d619f808d0112022c62a8c4518ce4a1c944812d025631d418f832301fe05740d3888b07620e941dd88b50576021416b5289811202346338c5525124a2e0b48c9aa51307f441f5287811202346338c55067e0c0c642860f06a6059c1b3889b250b07f40cc52838cee3d7a940c289012d486e2198435243549fe3808eaaa4fb008c05747e38e8a1f8a93dc4bb1dae021a93cc3b5084549de0bc8094a4eb0bcc1338228a4e7062c7754a5189162942938c04b24e1498602582991d993ee626a835324c2003c7dc5271853202622f1c5e3014d49be02f8fdca4db0dcc0f5526b856a46c2934c05b035602928c3d18700ed37ae64882851bd5499e05f902909c2499685784b101d53ef600b8fbc8bc71d0c40385e2a4c712149265007890a401c92650458a42158a756c0431d991d6e02c8ead208a3f72238c46f002211c493083530eb61c7413f526186a605bc0a0525f832a026292ec2fb0451496e12b820b0451496613082d6a45f167491752578a9a14f4315509b83e62092816c6ab0b2e477a7d4c2dd07ae1e227a4c33f01ca04ba342c02f05ce082c7ff41ad835a3d2227dc08d09c60d7c7d443dd8d0a0f7427d902c8eb3017c74c87ad2136029a3a4c2fd0c5511d62cc828706a611d43a487590e3a050400791caa4ab0a7c04f525389aa058c09e4fe382f6133c7f1525182ee025a7dcce951d9604fc7dc8278a49f00fc21e4207840e1f92926c05908a113b621e87d509d9492e3d487fb0b71492608584c6a48f15142e8524582f2413e278904f0fb1490e06184a0a483191c25a523f8386209291ecf47012148ee35c85d0a473102412f82d6a46f05e491ad1eb0129434e03790d2a46720a43975231839a0562917c6cb0bbd48b60268448a457016403b5229890a113a7edc04f1fb608c2913c251244b3c6433544ab891e12aa911c36302ad48862198480a43f057c7a6521d868a108290dc1030991486618f830f02611f6e3ed881a9f533ea40ab50dd802e437290bc04f01de476e017822ea28f01148a3808694b7121c8ed4955928a2554065895a94a306c47a44a4f8c8e1af24fdc50b07e21b9a4fbd015071b014c2244387870e0e341bd8a6686ef293c1b889f706da27ea1b8ca4f06e20ddc5284a578522))) (q (q (ReplayFast.packedGroup 6 0x2a945908aa70f6e1eac39c8f4d02b647943d08e99002a2efc21c8b39008a12340909267034a2ab615480a8954f1edc3d587391e9a060c8f28429007e0b8416f87a10e2a015c02f8e95154a2a9c5578aa915fe2ab2558c7f50b7d1ede5588fb3162a1edc92784a31ec51ede558842902f21eda2eec5dd0a012c567918b0496070aa41404aff830a02fc0468a9705b23b6c58140d38952034a558caff15612c0e0278f2695ff00545df803f08520b8416f80570e321cfc82f4aa582da3d6a139c6e50be1005601f842905c20b7c00a805f090e1c5438c8f550e5e1cfc0498e9f05be10a417087150f421c7c21e84e904e61f0200ac015172211745d74015885200547aa8057156210a400a87b79eaa017c22f8b90802b060c791803f002a2c7c21482e105be2c0c57f87b7087e1e8438a805708be2a923dbc52d0a662c542d0829b0b95005601f842905c20b7c02f84870e2a1c6400a87a10e7e1ebc21e8e9f08a213a415185550f6e16542f74b1f82f2060c0ad8fb3007e10a417082df16c22c7c0278fa7154e015c7d48715005e1cbc39287a1012601e421f82831ff53ea621482e105be015c38a872522ad3e9e05f808d02f2060c0ad803f08520b8416c82df00e23e9c92787a10e2a015c54b8aad15520bec76d8ec501d13e9e25180f105f62d9258fc03f08520b8416f8aaf163e015c05f87150e4a1e847d34b61808a117c58f8b3516c202fc0908fa89f6705b481d8f471eb53e2e2518f8a9ec73d8c5904fa985f603a27d3c04f1f4d3e2e5908b051ec72ce47aec045024239fa7adc2e105ba414a7aac2e105be00fc8bd8f4c9d473a8c2f64333808e0cca79ec5211e79034e17082db007a05fc0694f3d8b0a3a2a791c03f05c20b6c8e484a91e453cde027925c9e6700fc85991c89e4f0bec0388ec523ed3c8e0bf8fb30e653c5e2148f429df705d489a4edb83120d740dd8150837b06f426f818902a533d614f8ecc9753133c8f649418b4217ba49cc1212005245e7c991e71f3924467a0901a920f0d3433b49018f462002476c0d70069230e02b90ce9177481450048b5a0020fa48754791886a1e42458c1a5015d227e0ae912491171904339488785464532442c42b099e120c3a3488189c602cc813884690fb17bc2f983f10b5221e628586e490c7137c8c0485f8916029242dc0490131215e8a587aa898b04cc8234495892a13122ddc5970bea16ea429c0611f41213e1d5907883b7178c0ed913090970d4c2ce9150908f02fc0a841b7830a046c0db926680e310cc038902290871b9c3c183e5079120ee2f48480907315f412846ad8c6a1a0c2d886ac8c7718ec1774837811a02243f2cc5d1fa91f8632780e521f91e6606f92848f1b08f42ec87e48eb333d40b68c4c8e1b0cc42c086330dfe464236cc6411db51b5631685810ccd178e31982ec8a931c341a38eaa8a2f037c09643a581be0662199c26104590cb63418f5484ef0fbc37341df878e0f9c1b4414187ce17c2014c089194602346b7802902da3942015c32d1f9100a6014808b19d202246518dad011a35bc0d388431e423e2c41f802108fe00ac00c85131ca2067c733814105060a246ed8e63046209dc8248ecf07723cda0a0c089194602346b784d5005236b493b92350e6a128c3b28140805302346b780891946008400c80291ca21354429883f03fa20ec0ef84a3019603bc69941dfa46a47b41428d33032638020a0c08d1ade022c67480891946008400c8029034e3e140f3914f1a65016e7658e9504fa09e4239800f0281008602d836b011202340108c670116145c622405b80b6077c0448021190a0eec42542ff8a3232920efc83f011200843ac8c55011a028e9458c6680b7008404486d50eb231540468c6700b6329484380a300b6421c0108089194a1e346508c7d0daa1d6462a808d18ce3d7c1d8840f0fc2057463a405b804202243ac8c55011a319c94587990daa0224010878d194231f420886eb0b320dac0468c670eb2315405c808b188a2b4456a82ff0fc20e940ef88851222240419983d104e20fe43cd879700b620c48588c9d0a9224e436c8ca3061712342f141df8daa0224010878d19421e643f083a518fa1044375836b011a319c3ac8c550172022c6228ad115aa0bfc2da8917110e241c19983d104e20fe4476879b0f2e20c48588c9d0a92250436c83ef03be0b0c11a830a8fc322942da88ac8f331b54044802118fa1044375836b011a319c3ac8c550172022c62282ff1df60efc64d81691136227c44083d104e20ccc1fc8797106242c42a4870311611e3636a828308fe173435c90870042022465286d50eb23154141808d18ce11fc2e680a3917a0efc94580a28dab02240458021188a023436a8c668eb30224010808d18ce022c62282fb0dab145c64246d3911a1604454465386460b0a2a4c6870da513f60d78d6888db00dc02b90e700f10d6629690ba80bb190c1ac405b80b6017418543fd87c610821fdc72f1d321cdc38e846c86830d041814359868219e21abc4870eb109de23f82910b99028e79388a8804313f417f808b00422bc457a80a3199a0a141a9884b10ae086c1fe88468147194c41f82ff10760dac1dd884b05121522010c653107e13f417f801900421e6442583bb0436021c28b8c1b006e025c3978e99105237ec13b83570146069c28a8d8686af) (ReplayFast.packedGroup 6 0x10cc429806101163de43b484590cbe109c12d4aa182f2414254fc485238d2a7626c874695370bec7ed822b021e093c03d4a99899e167487f40cf822a42e400480ce952f1ccc394872f0f5a120c75385732499267602c8fdc85b7097c16d499585d20b940ab4279820a03fc8fb4015802a09e457842e18b2a419213cc03f08520b7c17082130506024c397871500aa1cdc38e82dd21de09e24c9c1cd015d263e132808693130da41f38ed292eb16542e54839817e063402782fb01e11c66271908284272d4c00a821315e11a561248eab0b25070e0e180b2860f155c8034305803e00cc11442db85e608aa16cc0bf02b1084e16c8a9f1072084c16d82d105a60d0c17082d905be00fc21480b31da60f8c084805500d60ca438c830713290b6e109883905b22a7c182803f05460ab415889750a5a3b4454c82db05ae105434a89890cba25aa4c4c2dd133a2aba16dc30505b22a7c15189751da20ac410982da8d2b2a6c1b142db85ba0b6c5578221130a262c4c483630bae1a544c7497585620ab4109883905b22a7c1828a9d007e17443cf8975152e0b5c20a896b0c32264a54bc5d105b22a7c15682b104be093c16c8993152e18647b9497585ba2cb414289749537185c4b54a9985ba0b7c5958b4e92d73dcc82c421390720b6454f8305153a00fc10991b105a20b4c127840f169e2d1c554875b1669084e4b5852d01160b7416f803f05460ac454d80ad217610fc0ad87a90e3a084c58d496b85b22a7c1828a9d007e10e42e88fd512d6093c16982ad0562097c54b80ad0ed2172c2d18e8b15312a5e16c8825164a02ba4cac2d9169e2a847b9483990720b6454f830501162a7416e82db007e26542968b5b054646c416882d3049e0954110825f152e26141ef8b0d065201a405a4b5b85ba0b7c01f8aaf165710fc3d4871d2255265641c82d9153e078418285d10b96168c4c982d105a602cc12f83e30e1e10824c9c2dd055a0ac42b2879f132e25d44c989950ade0a145b84a9f856a16847fa8fa10be20b4416980b302120fc41a18e8c907300fc54f852d10722a6a592c069152e0ca254dc2e105be10a40578055224d20e654f82d910720c140458a9d007e2a6c8d882d105a6093c1a183ff152e2c3616c82db04aa0884194885502122c3254dca9f0a5a0b6441c830501162a7421c82ad05623b4405690bb02b6084c16b84091535084e16e82db04420b2442a8985079a084c359814b06d12c6e7ea85cd0b2a0a02586c10504252a7e2149195153e2c348ce8f54953f174416c883912d60b4c15882ad1faa0c1454e8439015a172c2d1856504be2a6e3b48a9988b211a254bca97153e2a843ad8a9a92d70b7416d8b2a90730ad42d08ff51f420b4416980b302120d0c1ff8e8c8ed3198408583288c130f140a283cc8c0b197c8bf43078eea2d8454c4305963615b418283070c0a182416e85ad0a8a098c2e882d105621e7c4cb896b13261da441c4b1b8a8a45f413185d1076608aa586cb1b02b605e40b8900116192c6e0bc815f16492c5e2448ff6951f155c2fc86cb151d096e030808b04b6020c9054af9823a3f324cec997133a175c4ca4aaf85ba0b7c01f8b7b050a024c7508278954f03fc7fc4a9d802a2bc45538a9d16352a9e54e801516b52a7654e8aa7002a2bc2553c0611e463ecc16e82df007e3b4c58b82a30b3a0a043ba871d0f4a1cdc21e91e51f152a765b5801515f2214c5e88bcd00c22a7403a82d905b602bc76982ad155e2a9c2ab856921ee43cc4c481f7067e3fc607f812c96d709b47ea924696373c8c7d982dd05be00fc0308b17015e3b4c2ce82a305021c7439b809323ca0a1459681b916352d6e01f8b6b15f2214c5ad8bd09fcf0bec1154fd585ba0b6c16b8b2b87420ecc4c24b1780c202bc42982d915422c5c8ea8b2a9f5306149334fa7851640b27b1c48b22a93d6e0b190de90873ca44214387891248ba1b8c38706e1076e19781da8dab1be436a4471802611c27acc03724a1034601c80d09e8f0c648f94f2f867646ca793c29120913c3621490708e2f0b8438b40bb85c202ea76cc04120251e362b7878c8bc70cbc2f14b41808e496a581c48723d12ade19791b4901f15cc4074aab9fce10fa552c70b1eb11ede32491ac8727198479742cf8c7e3c3200ac2cf007e10a417082df07260054141829501262aac39780570e2900561c98015007e1edc296842905c20b7c76c8ab68f6f0e4c00a803f08520b8416f8ab700ae1c643ba8b0287271edc03a8015007e10a455285a1177e1234154839300be2aba552c0151e4e098454e82cf052a0b642e68b990d662d0492b8aa5086a2c9404684e109013c9e16782950b953b6602b9126938326fc4d286fb13812e6620782d6954b0b8416e815f15492c867f8822a859f1edc1678b2116c90b3e14882ce96c3167458a4b5b85ba0b7c142859d01263a8413f439385c20b7c38c873f014d0b3e5b28015153a00fc16c82dd05be0b6c130828501261cdc38e8793162a09e42ce82a3177e3b641678b4107e605dc1c94b21802a00fc21482e105be2adc02b87150e5e0a140494b1fa10e164a58ac2dd05be0a1413f4b0385ba0b7c2e58eb10b2a2c0c5df4aff81fe0772557cb99154f117c55b4aa5834e3d347a3813a8f6f00545ad40d38e6a3d3200ac0150f6e1e9c3a780d3160900563db87a11d2a)) (q (ReplayFast.packedGroup 6 0x117471f455f84c64ae42b685ad0ba61b0c233855f1cfe2aec60d4e7f84c64ae42d686c30abe37c635289b895773e3c3e189b90d4611746f8455f88ce098c95c85d30ada00fc973855f18363e3c96b87c3021e2c7c2ae8dee8abf098c95c85d30b5a1b0c23392e71fda00fc3528abb00ae3e3c96b88150e361cdc399810f0a5a128c3c98729163e1814902855f0b0e0bac17b9153137a056c37f839895771a94027846704c63fb401f843925d22ae455d8f0925da0b5420a8e7f25b6302a73fce7f036e218c76e83290dca157c2f952ed95762ae402782a3055e016c6058185036e4bae05f8ffe9e13048c08d8f08a5d31a9401f8183012e1cd475e91a7185a218c8918c089e132ae455d8f0904020b52973c56d25c63e3c3e1845d25cb4abc69252e398024b864888c2aa46b48d479b52df9d9644e23e1c03f0f854b76843822ea5b705ac89152d985124b62891c0970e6e1e4c02d83530546448c1ca52d9a5b232cc4888ce0a32317dc8c852d98a32098c95c8ceb199a1a9401f8ce10306025c39a8ebd234e338c4318d89196d43fe2fb90fe8f87121c3e152d79f1e3f4c85f52d585563e3a58fc8150e3614b42518b1f242d4b4e1468fe6a5a31a940b591dea573103c95c50ab8a5a42aa967c911007e060c04b87330f4a10f42518d2f00b63d746b552cd9ef23a5a884c7ab02b64422055c1a501554b2e8b98f8ea5933a6482f52c78f561ce41448f8e8557123402b872f0e663a6439480a5014e0aac03b4f099fda3c22962c28d17994b0e1a99020a5830a2474e52bf891a4af61548817902e024a95dc71902b1403e245900ea423060c908514fa29e08ba95cc28d05ad3e9e0c18fa68a8f151c324822a855703dc1ec82ab0ebd4ade24187c280b70d4c0b5805b20c54ad61448092a56705e4958c6a309e14abe4888e369ce734cc6d6916d1c7d35066a084a91ce530ee7368ec91875416617d9058973719845cd525180160154928519d807e10fc927852d23394ab604b852d215149469288ed2a4fb059488090629ff701844c78047215a10cc3308ffb24f94aae23d84a11f594aa60bc91a6a54f093c175822aa42700fc90951b3817a46ca91ec17f0d46477a54ec4831539438e0af923d21c54a9621b820d0069166e17180ee89af166c26b8746a54709242b450e382be438a950c33b06514a7e2968814a53b46c41249026a52b4a547b5529b801644e294cc0c1096117062aa9010883310642e05297a0d21f549475295802e4742949c59915554a46057802301d20cec101528f89aa12a40b484eea51b0bdc076525f85ee0d3a14cc29924bd4a2e17a834ea5131e1c40052858d5605bc27849f986a627e2941c705058149f60458433236220940e08f730d1a0924933c39308b1263e0238127131d2b761f0841e95b72b7456d8f72a4bb13648b7525b887e3b9c2df5251854644e289ec4290f5a44f43a35235805e47da917c597090a1d1a894c597090a1e1a754c4a7094a3aa2836c03b022a41a4254817522513bf68348efd20d9482e4cf89bb07ca1b9a902c07700f2043c1279216a3e7133c89d50b38b320a1c8594fb982de3ee28f4c6690f96081a8f3c5991109478e83484a902ea478c3d351d78d2e0d9a8eac1a909b214028dac4a91b4946ce05f81d8a35b0834295519d8946485a8a4c04b229146462cb85bca30303c40178230a1db062c876507f8a3a41fc2ad517f8fce1fb4407517b8d8a1c4a892c1252249455e1dd822ea25b0c7c89651558c4a154a8a8c38503b5453e10291388ee71dcc89c514d85c60b9c1175149853245228a5c00324a514de41087e90a6d45260cb8098a26b0b8c17386150c4e154c117512b808a047405e80ea84af099412b8328a1df166454e4fc3831a055a0e8c1d11f8643ba893c0ff0651449617b91f6a1ff165c55550fd89aa05bc23a50ef95f20762873c3e705790746023806103a2439a7e1c04700c23f0c782505b808e099482d50e79f860ca2740c1d305723a02836c1630076045405c906ca1bf073493e8158a1671a942de508389aa420a858c2fb0789420e0b184eea0e3221481bc7cf1fc509662678175095240da119c2590465416e17b82289ef73f8c3558f7aa0a705d48295059817e06348fb505389524142821c4cf09fd0b6626f82d8a05b0bec0965027904a479c8d850238316211a809c17703d5401e1fa81ea9ff7022c03080471ef13fde030806d08d13f5615880b307c60b4a7d9c22b117a0b5a7c5c2e305ce08c2791c25f05ee08aa750ca4d08ba15926a1c9951a86055a745c15905d2350e06190a298bb023c62e8d42935b26b44d78575136136c60d182d9033d362601f816d1a02342675f80969a0f01a48a44d0189aa05b42784bd1816a008c0ac4bcd85f6064c5bdc40f07992dc623d85cc96d7013c5b5822b237a08c412a825f16360b9c4b54b6b85c60bdc82d832316b701ac7fc4b53856202ca5a7c06d104a06fc7fc46618cbe19840368458966b2cd40c1817f1a012cd66c4817d1a0d2cae25491d720d12c9604b8f4108792c6e15881c101691d56834875520852c3620a826b05ad2abe5d284a9160d2aa60908fcc9223244483442699a0a41a46d2425b9b6205fc6844083810646c415882ad104a10cc030808b008a2be47e68f79024a441c3b4865f08b1020e041826904da46c415882ad104a) (ReplayFast.packedGroup 6 0x44c17584ab038208dc67044d7807e024c22e872f1d32018c65e8d9f20be1f0a255c7ad085212149178a9f16f644f424884ab09ae1f126acc2e3254134fe01f92d305f63cdc296802f087e47dc3d5810f0e5a42fa694c485227934661468a9a80f7045403d4be380fa2f6e0318da8819f013c17d92d31e6e00bc1068ef501e101ee03d92a7019d2dee3d692630cae1eb42cb8485153e44f425f4b6b807e4ada594c04f1da60094035822f05ee43d2555d29f25a529660318c0e943f05ac1ccc3532396003c09d41c18d4a0fd41cc406380c6070450cd0f703ee3e4a2afc60d0c2e19748bd4475837205620e1c18904050706031843903820ad48d8846900c6070428c8b7a8383070423a85191ccd0706144847500c600fc531855f03823b4c059806b1432097c28c81c29433018c23a80b31da601ac16a841b082a070e5f18be71ee50706031855f03860a2423a803f085202cc0dc81c10a321b9c1318be105aa3bdc70181f114b2016c0b583531432176c50f455f807e0a24531847500c60ab4158855f0a3200fc5f18be71cde25ac488825f1a7e4ae409182f71c0648448ce4a638b2e14cc2fa8aaa8abf1464131806325720ac4151828908ea00fc2148e0308ba145402d8a59037202bc011855f20fa0614271836302a1157e2cb803f0852157c04b87370e5e1c7413e8d2906a248bc266815894b335ec6bb87f99532060c83144e98912497223ac063007e1fe44298f9d051213a423a47f980c61fe421c8a59056a46c42344a59807e0a2452c847588ea14cc2fd929288eb018c3fc842917b62f7c28a8e7714c63b4c8d880b300d6391c0dc8f73090635f412f84d917c211d47074a638ff22f7c5ed8063007e0a8c15682b112d60c4c531828d1c1e39b402d89111afa34f40c292ea94c7018c3fc8bdf17b60ab4158896b14c3097c20a82d694b3018c14484e923621fe43dfc43908d113a601f90ff0a6614b42fb80630ff21bac2d684290562356428a86e70f7e0a3427486c30d4a3e9c54a86cb1cd11efe15185f714b202bc0dc8d1916521a945b587be94b31bac7de91bd05923c3c52c8a630dea298268cc2a30b2e06e40df80ad16522dac6bc8d18965317dc2cb8b9f17aa2ca458b84d9225220026bcc2db081e2dac7fc87bf05c60b9434e83c49ab30a8c01f90ff0a6614b42fb859700c61fe4214923f104a06e46ac828d09d23e9c9688d7289d300fc87f85331c16381424484e89ab320940dc8661247e165c5b587bf0d3a35643528d189ab3198420782db169e0b8c17283c49a33382c6ac927d1a311efe2fb85972322477c3fa87bf162e34ec0b28d7892032404764447582d611d26f9c6a52321362614682da99df14b49694c41a21210fa5f2c339244d1fe65f286a30dd6018c2148b7b04c64ae43fc845d0a2a39642678e3f1c02120c2cc81830e8e30163e791a68ff3098c95c8289007e17dc7d384e9090a122428a845d1be513a6351803f0852165c2fb919123be1fd43fc87470f4a13a421e4be580c6098c5f282b51d6e07e416a4be597ca17dc7284be59ca2098c03192b9051200fc87f852d0c0a14545f28c051da60b54059801700d604242018415229a0ca2602c6cb0b5a1bac36182b10dce2a543528df897cb14547254be1881e3e025bdc2b51d6e07e443e858905a91e5680d8f411db11dd626c9055213d157631086bc86171b2c1854063851201f414480630aba34bc4888e4c898730144888c3686ab0aac04842f1a1a6130c22c40638aba14641448b7b00fa1dd46208063102a2f945f08e030ba6031c01f85350a6239bc0c180970e6e1ccc3c987a5087a08de25286ab0b32477c2ff88090efe0bc41aa879480c71dd46c488150a5a00fc620877500c6056c0c280970e661e9421e84a3046e30bc09082611272451c17182f71fda3fac5bb9123165108de01f815b012e1ccc3d2843d09461ca439b87fb0eea16b43618057240a3c3c78189bd0dfe07fc4d1406398821dd40278439046e30bc090826112723fa4011806500c647dc85782e31fda3ffc3b7c61b096108de29a85ad007e10a402b8f8f25ae1c6c3978733021e128c39480ed01d601e478780b7066e1c5411b82510ede208c361866b137931063ba803f19de380c73d8be117ca4b5462082a9259e39ba677ccef1b131a943518e0499df00fc677815b030a025c39b87fb232239b46c48d7c99df397c027803f232233bc3fc8261221a3fa2677c03f0b2e46442fb87fd23be1ce47c78f0896f70a2428c803f16f6442c299843f0f521eac3fd8739012e3a94701818319dd3a962fd8ea4a55f060c4b2510b8aba33925bdc2890eeb00fc207828d03260bec5bd83c30d3a0d44027859924b614b4118802f040a03c413f84a322161dd291ac5970bea16e28c3c057230d473632e85f29e13307c0c18c369cff0bec91a4df1874e055a6a0c02f003a03c269cc7270e7a47322aec2890ab92aee17182e50785157e0be81831a71157696c8519007e098c2af855d08ce2aec61a8f8f25ae1cbc08787ad163e155422e8b031c812aee61a8f8f0e361cbc9648d408abb098c2b6803f0ba6119c55d8c351f1e4b5c3e1810f163e15747204abb8ba615b455d8f8f0f861174694d2af1a512aee9708c068abf098c95c92d90a3216b42af84670d862aec6f892cb183537c62fb8df0957715b46198f8f0f86)))) (q (q (q (ReplayFast.packedGroup 6 0x3e4c14487c31176018c01f804509ae05dc04b87330f4a10fc2968261229a2ed40e844d796ee2dcc879407d851201f40e0845f16260a243e188bb007e20540bb80970e6e1cbc399871d1d321eb43d2843f087a2c5471d859909ad2c563e18ce4902b00fc6688df50b32024c40a871b0e6e1cbc38e8e990f5a135a589c0630f8636a2588c2890f862f8a587c34d02592afe25582d105ae0f8420b921c957b31040784aaba10e19dc553c63f045d296619482db05aa287e1f285f092f300fc8524969887e10f429684a320f50b6e15782da8b370ba42cd48bb8512070403a804704c20a343e1807d102a14b429a822d0456082c106845f12d2159c4bc805d04763c6c4be47ed851a00fc21c80cf25a61f160ad92ac8f87119c0e04671831a4002292c03f257d130e20882d6840f011c13084ab25a63cdc8798525040d12ae17182e704511016208903085b70acc19441c1a1860702103c60d0aa507060e08c2f0512070497182db0382081c1448671007e1f1404b87330f4a10fc29684ab056a1012255c2630c0a12aa202c1c105b6081c01f82890ce21f1404b87330f4a10fc296845d080912ae05984ab1da50b6e14482070ce2070401f828d0f862afc55e8c37098605e417d80970e661e9421f843d0a5a128c16d91bd1fb62a9c05747c3851a0a2433881c1007e098c16b87ed091e025c39987a5087e14b47d987c304551fb613182891555081e0e08207185d1f9e74f85d91605135e243805f1606296c8979269219e47a2103c28903822054296820725c5123e0bc81711805081e144867104c60704031803f25a62fd404987370e5e1c7474a87c518360e6401f80930e6e1c742cc8b150e5e1eb474c88150a6214d438d808f0852117426b82a3055230cc61384870eee2c0c52d8747034a155432b8207091e13342f987ed10561f9c6d884d3108e302a3e2c17702f230723e1c3b111750e660d383988ce3070452c44d788ba2fd474f8c268383430c0e044ab80d60b541f18268880b098c30282b1055a018c01f808f25a609a405784050a3612ac18980ff038e31740cf8097221e454a255c2630c0a0ab41588269015e013c8a6808b1ff2076433880bf0b264a9452644058a26341c131860505620ab40458063007e023c02792d304d245348748c5d033e02bc7fc80970a0a0bdc3998405221a03c2202c02f006208bc24090870b26149c5264269809e453401280691f5508de2c9822705ad070601f8289102a1c6c049852d0a6a14c439b872f0e661c7439487a504d2135c0e0823724a23e1c03b824f17b641dc0898b11161e2c4c6938599095634f45b582b501623e8469d80b305aa005c012806903a62c7a11bc03f01261cdc38e806323620a8c6d4913900161f0a0e0c4d704d200fc14480930e6a1d9439987a50e521cdc3c9871d0e36128c40a85310a6a14b421480c71a321f1450f92511f0e48145a3824f05c60bac2028b6b165205dc0e08f55046e0ad405982d5034a0fcc8094237807e2f7411b8c3a9653383c5bb8e0b056a2ca4059440585d637d45cf8e4702ee070415a80b11f42392416a8069080a35625a3c03f01261c6c40a85350a621cbc39987290f4a031c50f87c500ee044c2cb8e3b17662ebc2554a1f807e024c39987290e36128c40a852d0e6e1c748d882a3253646c415882ad0866013c045806d1ef23e84412866100ee481408782f722a63fe43b480d91d06109c01a47c5807e024c39987290e36128c40a852d1a32013c06387a50e5e3a5439b871d0a6214d40318b4916962d345a38d8b0f8a368402c920505ee166450f8dbb16d60ad40588db721ea02ca50fc03f00b201dc3d684ab01f22a7a3e2c08b086601b441291b1034a0a8c50f91391a9208147b444d784d2135c5ed8ce500ae1f0e83b8d2e89af0a241348bdb007e024c39987290e36128c40a852d1a321cbc74c87370f2637f4672817700ae433c9028e5505d607042898e6084d30a2440a852d00c6098c30284d70f86117413487c51ce60ad40588fa101660b5400b802500d20f8c58fcd59045d1f1601f80930e661e94394872f102a14c429a871b25ca165c3d6803f00b2498c54f807720ee195c07c8b05095509a601f80930e661e9403182688f87135c14488150a5a098c302803f01261ccc39487370f261c6c251804f1a32453422e87c30f8a2c7c71f8e0100b22dac0bb92051cb20bac17b8d0703823fe4733806b082e0ca415882d4963f205438d803f01261ccc39480c70e6a3af43d2872f0f5a1cdc38e85310a6a165c58f8b7b00b2498c54f80770cae03e42558b6116c92dee6f78e371fc6144c71c4b1f807e024c39b87fb163e37bc6f98e40963f00fc04987330e521cbc3d6805924c601dc2aa810f163d1f1606388150a5a181401f80930e661e94394872f0f5a1c6c25185310a6a018c3e18b3d1672367c6d6859900b212ac54f80f900ed1f0e15a80b11f4202cc16a802300d23ba41f18d5901dd135e14484d7007e024c3978e9908ba1f145bd805720ee417c3e18d2496f732cc8b68cda8f8b117426b88150a5a00fc04987330e521cbc74c87370f261c6c25185310a6a031c68c87c500ae4814175905f0f8637bc5ca8b9102ee070411b8e368f8b031c01f80930e661e9439487370f261cbc38d84a3102a14c429a852d15e2336c6668af50b3201640bb8077240a) (ReplayFast.packedGroup 6 0xbec027807d007e056c45a88150e4e1e8c4b4c43f087a14b42519180916b304c0bc8c388f8702ec34a8283097e013c2b6807d0872064c2078bcd05f606dc06783c3049e1a3c3e18c311c9e02fc236816d1ad91f0e07886470a321af20dbc261019d02ee0db80bb1a5e1d7e7868e4c80f70a4403d475186460c4409641b7836e02ec14887508ea71a3412383288ea3098c2a28fb3248d124e18884928a8f08ac7e391951be1135e1428e02897f01f41aac2851bfd06de05d80f980fa03e409acf0d1c9d03e603e8d30817706dc09a8355017601f422f871b007e024c39987a5087e18e439787ad1d3238ec5818e9f047a03d483f40bb836e00fc8558355026a02ec0db80c7097e00fc049872f185e36a474c8e9500ae03e42198e4d0a8e05e482f8e5f0b423ac475782951ad637f40d392c2897f1454148803f01261ccc394872f1d323ac425f84d7091a122c73b45479b52433c72a4525a44211a21aac46706a913e62e885cb1d620b5c16885a30a9229342c94355817604d40db835508ba00fc049872f184e3a643d68e9f16060a8c2aa8941225e30ca25fc5cb1d6216542928c3286ab02ec09a81b7018e117407cc03f25ae1c6c7c7872f0e661ca43d28291007e10fc29686390f5a3a6400a85cb1d6203e42ca8355090e296c32c913c89270c3c16140f98f5a3a6421485cb1d6216541aa848714b61ddc3a380f909f212fa1aad05f1c7d029619b80571d1e029411c8354826b04d42338ce488ff0a542e886bb214104d667280bb036e04d21fdc179030632ea09ac135002a2fd465e8ce1231605e4397873321761ca43d2852d08ba336c1488af50b963ac42ca8d2919d104d61fd813519990fee670851519c60a9c28c8cea826b0a5409a858f17310a9e01f81831a120972109c69d0425097635391a684270a442e841358a2a117414a8193081e2e6455d91950ba23ac4169825d0d760b0c18f832107ce0fb426590a10786080c06080e50941046614a923a817701f405d84671cb903d62ce8524817706dc03e803f085202ec5eb8bd919e230fc96b8f8f00ae1cbc399871b0e521e948fc843f066e18e4104871507f603d415282a6817706dc34a821304c6013c063807d007e10a404792d71f1e015c087872f0e661c6c39487a5094647e421f919d066e18e417d82090e2a02dc24980f501d6151c08c81e1033e04d423f80ba8a8f1d4c23fc76d04a208e41fd42a7854e1d7a1aac0f707b21d42109c07d186106de1428283007e06dc3e1896908fe33441098c1f0a8e42ec048852d0e5e3ac474c8e0f08be44bc6fa421396ea0a0c109803f0a8e42ec2968eb106aa383a2a3c1791c0911fe233828312d21f0c0db803f085211fc6668f4321760244251852d0e5e3ac42e88e990f5a013c1318fc70956151c3028b7d097a296c22e8c1920be37da23fc1e10506056c1318545248e3c9c7e391950c0a151c23f847918ba22d46a149698f862d1a443c48b230d1f0e14187c3008a221c13082fb09563cdc91c82d105ae2d0401283ff010e0b0c08e85a123f62962443c7c3050610e42338261019e4b4c0ad83588f8706dc01f84290f86221c4b489751e8642ec04884a30a5a1ccc3948d19185d25d6141803f02b6057c0bc804f12ea1eac3968815186d25d65b08d7292d31f0c0db8283007e10a45fd8b111e8642ec04884a30a5a1ccc3948a9a910f1f0c0db807d187e33c4443824f08da05e47354887963e0a0c0ad8d3e8f87098c59481b7050601f434a92d30a5a42ec0ad81791a7e30e234ac07d19cd06de0db86950f86119c6c547c3808a0a0c090846716ee2dcc1308b148d2b06dc34a82631bf91a560db828300fa00fc34a8c0d197636345968b2f0f86056c85d80910a5a0aac7588d8e8f8701f40db8d8d19762cbc5968d8b050600fc2a28eb11b1e12341548f611a72043c3d189688d2b0a0c03e803f08521a5460f8cd11c1a14541688e0b0546381424584cf1d1e221c39e843f0f0e14b44ba469585062c3416882d70806106c5a385451d62174434a82c2836f06dc130828317320114233828316922d3416882d707fe102481a811d0652090c79b41b78f8606dc0ad819318222c4c66141b78f862dfc57d87c3050600fc57e824f036e30448fc87270e4a1e8c74c843f0a5a3ac482f8dba836f10e420782d3157608fc02782fb179a097c1e186b307ce0b0c1b485a123f606dc16d4afd85062e6469f8c1095f70a0c6618afb15fa103c5cc82d3047e0bec5e683c30d660f9c1b48ec520b12dfe3e1807d1cb91f0e1318b290f8601f45bf815b03262c4c6094b7f8f86098c141807d173234fc6094b7da32a467a3e1c07d0f862dee1318b288f871f0c6624b6b834e494a5b0c0bf087e10f429684a3232a17440ab83a701e12d2e0ad84a31fd12d1e03e8dfe965315149694b1f99de42ea58ac0871fe60b5a589d0bb08da14b412792d2962305e467648bb9dd21822443c7a10f563a6439684d6902b00fc69f824f23f11f0e13192b889af47e40e0c8871d1d01f601f81c111760a2403e88531f3a3e4c1588b1109ae14cc531843f0f561ce404b817102be05dc68d8d5b16fa2dfc8e944d7962201f40e08f9d05463e4c1448063007e135c3e18177012e1cdc399871d0f4a10fc296804704c243dc07f812d067e453a3e1c7c3117637f226bcb1100fa07047ce82b1055a)) (q (ReplayFast.packedGroup 6 0x1dba1bbc6290c2a12c21b8c37706e2284c507836f1421284e1c0837514252fee02782fb04612f8e07f8101015d2f866438c4f02d231825eec6ed13452f6e2d1852a8ee71dcc39e4bd9851203d25ebced307da02ba12dcbd704b631e25ebcbd7194e05c469b4bd782ea05e462c4bcd8a0612025cfc16d0121127624e81070189217e02b885e9687190433b47798eba1de47e2413980a6098c5a140078e624ad40038138972b0b9417481b9030a05425c8c6150c520b8c1748b81896203c21e1c2e505c6103c14a83c296ff0aa40534b7d832a49525bcc18721692d1e18c830d168e2de4148826e96c30b94171829516c125be2ba858112dd0b3616182cc96f30b9c171854f045d2dde14a91dc96eb46c45c943c585360f125b9c147033d2646029829b168d261e4c3899106f2268a5b6c31706360b94174815122b626525b0c6b907892d4614280f4969345743974b4785ce0b8c2a7823089570a442554b4385ce0b8c88844ab84c212aa597c17f16852cb6355894c92830ad44a04b2989be437a58cc30d063604c258ac13101d12bee075833f01e11fe614287f8877f0a541318545248e0efc1154af98e5e47921afc0bf06be3f0a574c06d13252b9e0af84d921c61224048801121292b9614690b095c7131c310c62122ed1596293856495bf05d46464adb8e5e4ad2563c26325a52b16213822c957b057c6af45df8bbe1eca52fc72f0f5a267227cc2630a8a13e252ec41705ad29060e680b294331ebc3989280880b0a34202498f86a205621c3c807070d22d626f81cd02a5214e0e682d8902b02fc7e1480389aa058c95847ed80b21f16242916e8d2b1aac70144e78d4a205225fd04d13391196149818f013d04ee19c8250823f2a64602408388c612fc23184e70276020c87b811f1ff6018449c898f163609840238853011610c42328b151dfe0ab410590450ac62f8490740838276020c5c290f7023e01844c78ff88277118c09d808303a31ffc645413b88c604ec0478261008e43dc0418f9d1f26117c23382a3055a0ac407f8b811b22384c0e883291a3a2cb419f8c8902e2385494085f505123dbc39b852d0e3a453a09dc46304c2020c34a8f9d1f260a8c15682b1170a364c0e88d1f165a00f40b88e1f25020a2409d46958106119c70e44e781062e1a25fc08310a6388213dd00d0f9d04ee2ce87370e5e1c743d6827b00163f72041c4bf04c20114041813b0872119c3ff913515ae12fc0308fcd15f204947fc443b89ce10ea25fc7ff10a61f1403087ed097e0a3c87b81ef015d12fe03087ed163642b4041813b087210a487b898f023e3fec7ce8f93239e119c15182ad15b612fc34a848909b2167440185330bea440480887a10aae10fc6448c5290072b8c5728e968fdb1ffc7ce82a308ce020c09d845f1942165c3f68c5918a614cc2fa84850aae178440088030f461ec421f80011fb91fb609d808308ce09847c990f71fe232841a28041193e298c14182d68f8b04ec65140839432020a25fcac7158a0ca2041c2611f3a2cb415880830506478409d8af909562b5c88344ab808e12aa041c2611f3a0ab44298b2d0106119c2b491e102763f3457c81250d2a478457c84bf008a020c14884ab21e6196c567855714be29042c08a5c8d2b018456f8ae11ff112fe7ce82b110a62ba4573910682773e4c09d81f721ed081e0b28d56827701f421c8467097e011409d82610d2a0a0c10384ab165243ca34ac261027612fc022846700fa00fc3f688b5012e1ccc3d2843f0a5a45345de90f2827712fc02280831f2606947ce82b1055a00fc21c885301161f1414190f704c212ac087812503a20b5c306861b07e612c409d851b07fa47bc28282fb25a63cdc182852d005e120421f80f10b2a1e843d3815b0eca07a458c8b4516a22cdc242900c82771f14141826105ae0fcc7ce84bf008a12ac15882ad1f26074487b80ff021e069401f84110e1e04ec2e8869503d214b48a287628f8b12fc0228f9d05620ab47c9803f087243dc1308291095603fc09281d105ae183430d84b10f8a144c1fe82fb25a63cdc296802f15791f1601f91b30a360764208870f16e217443e28afa8d2b05e40bb8b6f16da441a25fcf93097e0a0c34a44bf965a12fa34ad0f704c21a52596cf9321ee0984148869581fe1a5416b44bf80fa12fa594c28516f1070e0dc81c2963f184c7714b1581024b32589ccf702d6060c67e44c3852a130a588d1b51a09177e40385de95fb03fc0ec4afb838e1b1c0ab4af582b2054c0c48362957705640a9839f07520b5a54dc6171e1525a630885aa8d2b0d1409643fb83260bec1e1413f87f632fc0bb8cce82770a1459840f985f6013c4b44093817603e434a80931535003e09d813f001e11cc13f4093807e024c39987a5087e1cbc3d6807d04c2117c71e8b030ade15cc4b84a9b8d2a03e405d807d097e01f4618803f01261ccc3d2843f0a5a1ca438d84a300ae47e481592050afe15b402e89b692eb015c85c481587ea0e523e1d15b02ad0eee1dd80ee897f34c44888e4e836f12a472740f9836e03e21aac25f04aa0ca20dbc0bb0ada01f43e18261036e42ec29692d3097d06de21c828302b606dc1aa47c38f861a541418815097d22d645a8177030636ca45acd8d02f2381a40ac07d007e10a440a90bb01223d0c296873309461ca468c8c30902b) (ReplayFast.packedGroup 6 0x4a447682ad00fe115c6ac807307c602ca367c52d0f3e1b3a094c20122bd007610089ff003a013c09449ff8a5a0804116820b0d8e197c55f4921850e320a48fc91f124231240b78c569243059c795491f82fa2c4a468c33f05c60c0c097860d1d2e082c19948378606184c06247998f3222341008836911b22a42bf888c918f28dc2b989f08f871f0c0a847f19462285c1be89fe855b0914156479f8afe15ec46646cf919e24d42be892a8d8f290c5258a89148a2a1a156c24b11d9052e1ef833f05c62b6470383630c2e052c7f58ee8848f04ec31688c68297091c3f8833f07be0d8c54d8f69083a2b647038ef70296183c18180e300e208d4171861706aa1a5c30f882b0f3e1b1c476824d0be23d0c19f841d051e0b8c1aa87e10be2158c7938587055a1b3a463cf190cc91b3e098807516622344367862d123e3c6c463491f89d6326c6fc88d382ee3692367c91f127e238449a88eb09d6176c1c88e08855b0b8c1aa833f044e04c403a8b3111a20ab448f893f126a24ac47584eb0bb616c473842ad8c5a3c6c4244247867e0f7c1b18a9b046a183c18182e31ed2107430b83550d2e19f430f882b0f3e2b64703921d0d8e1fc43f08249058e091c1568b2111da077421885cd0aa615b427b86eb0e2204c403a86cf11a32484468893d0c623c6a367c8770c5a199478d8819119a234c46588310bae1b3a598c88f114222bc45586371e352b667b08f6495970a2c3558c0a95932cc45648ad902f62b2a598cb3116de05dc5a24b3182f2060c5984f6983ea07ec703cf6907be381c8008ef69c0f11dc7034f7387be0d8a7b7c06b055a02d27b4c33f07be0c0c7b0c60f06c53d0e2b685629e830ce43e34129867e0c0c094864d06651b1e10586c691db038c4764ef39de61162629c03b091611b478680910e661ca43978e99006e314a2f4c47b0a2217a41f785130dc53c7e2d48480987f30fc3ec4f0b82ea445a784c6a3234d3bfe2ce8f629dc743246fd4ec18e8a230a443c1af110d3a6e74d90ce9d7300fc85390ce9d4b2a5c85d45d58baa4932750c03b21523e3a4a0c5a101620ad44a091f1016617c406e85c881e7017c24380f29d2719cc767863d0b9139de8c581791f6939ce317857b0ccd39be34886e09cdb10a454c4e6988b6309a724c08b1d71132e41280af00d2132a27ed2871a8a13f465b4e479dba3f7a661c2a919853856219843108d1383e26a87ec9ac30d4c6b04a85895e48b2524c6250c3e1392523c7110a3529162bb8a469487290c5428a450ae22922542c57f0af22a123cec79d0ccd290e2c085750af6290a706c5d710b5382e2e98a4c90b71b442ff8835901620d20cbc19710b5381e77b8363017e138c6ad47fd8ef21ff2702c7790fb137de26f918d21da073c606908e9beb12b425790a09be7029403b4df1806e3f945814dcf8b4242326e5c5f10bda09242b34dc98e5e462a414c15f1051370e90c8afc905320a4397921e9b77427c7498a508e97133c245874a9b6f12a45d4485b853e216a6d9cb9f02da48ca15bc2b71e0936863f788088f3b48042ff46ad8dfa0dcc1fc879d0d590cf6171833d0651299e5338dff0d4637e2533c6a51f950e3e1c7837d14cd363e1fc8f1f226129a61b78389070229a26c6c311064604c268bc17902e2345a68dc2851a352d1e0298b46953b10ac54e4d8b851a48e26bec2491d412d3e3308b4e9af710ac84941b58a7a06d26bcc0bf223d2cbe0b88b2e96c310445b044c189b613026bbc291248d1b5619c86d4820f041c8784d73890e3fba6adc08d21d51e1616e87849aaf02348744d498b3a44fc4ce4387933a155c1c387b29a871ca43d2902b087d34fe348848084ef27ec13b80b29a7b02fc88f8a0e9a7706e441240f38be217b4151855501e534e62458e990e8e00348674d37816246ec4b54d298a2637ea693c42b245d34760b6848d034e403439791890002000c7ad4d1b8512370a68cc72f0e661eb43d28b030ade10fa67ec43f0faa13c20dac20d0ac22f6a088c3d9066e08e408881b499ef3e84058919299e30a742e54cef8bda3a8c7e84ced9dba411a541c6250c2212d2540cecf1116406253ac5fb137129ce14492bc887714cc2cb84290fee1e8c3c3843b24691a56351869494e329c45398a750dfa2a0a539c6ef0dee29ca538ca7f14e21bc45404cd18242064c1014ccf82fe3b0480d4cc59b9637242fd8dce998749bc8028cbf8bea155c2cb84850bc12f768ab822c952b2f5c15e4a798ede0ddc12b4a7799160a2470f49c1938229e453b8a9517b929e637986f70dde29e254ac6ff0dea1bec54a4cbb9ca6388c2548d34991337146e984a91a19318618d8629098d2b76164834315b931760ba90d698b301e4629c0a5217d3106881873c987f1ce48c4435f89c60d7a61dcdb1237d30e626f808d2441307e01f842909aa307a61bc37903b5307e3a3872f173d063e0c78fba983b264c0e68b29183301ac87380b29827190433c4c11806e025a606c18f24e114a612285290acd302e04a87370e6a1fec75e90170b7d301604180ba8207040c22a813121e2159c03f8081048a00d2601c3470c7e1c4433b4a138df64542508c6570a3a45fa507c4b3017e4494046876f06ee3b740238feb141e039408e832904ae082c11780350c961e42507c4b3017e3b7485790590962125c911476f8c1a))) (q (q (ReplayFast.packedGroup 6 0x207e40f82b516e9207e15a86270ada0c6422585670bde16542f987e115662e9459d918b0166142c397888517551fc65aa87e108b62e4c55980370c2a0c342b686790c3a2f042ab875b136a16044d94475899a13542678b2705ca0ba423a47e18ffe2b4a3e1c57510e5176e18c830d0bb518de01d905f0e7a1cfc3d187290c6e10fa3cfc0371f051dd621584851a911c8e40f8f8e8d370af405946378ae647e2302cfd31d4d17f63558f968bb709bc89a452184de453228bc195205d0f664c6836d133503de1ec80f70e45115e2f786e2884f260c4db4407851231ea1ebc69b0f210e9626f881481af035c646435b87ca1b92147c24718e62b7c628415d8a1e0a3c6348c5702ba31da181cc63191a05a462842ad8c3612d2147c28f1e2a312a147c17502c63122126c16918bd091e1238d2102e23652123c17902fe340a0fdc65f0c0a1b1c5e7401d803a0cfc0fd4219803a0cfc81641fb840240b20a5c48b0ee9040e1928b5a81af2af46ca40a38146315200ec01d067e035c18e824c81c70f5c1ad40d7848e15b402e8247003a101c06b40df81be231c51740df81be27ac2b889ec81bf15e42bf8a2a81af091c28b80df03f6148419f80d70c9a086418140d78a42145c06f81fb048e038c4b7856d067e035c18186110ace117c09740d7874a091c2b6851703320ab4190828f0f3e052c3f0833f04021f0c06b40e3911a219a06bc30101c60cfc17180d7254a00cc2138103146d101e2b680851de10e9600e83a48433038c2b68219044225bc77c84330042115c4ff43db8bb60f6a123c01d048e0e96100870f0845091e123851701be07ec29082ad051e1e7c00e814b0402108c375871112a61f841e782270bfa18dc5198a21145a28bc7b38407074918de4b083cf044e17f44b38f67106620748e089628bfb287451f8a0d146228ec51e86870bb61b44419881d2381091e28b80df03f61484147879f003a052c123852d1b8218dc10084230ba21bac3f885fd0b6e346c64045fd940e28042ed8f670b6220d42fe47f1943a09c4502466592ca259c3768962848f00746e0851701be07ec290814b0fe20804110801d08461c4412346638b160172123c01d08461f840a585210a2e037c0fd89e7051e101c31b8247147a286c4f942478dd6091a31bca09141a0df44fa44078c6218dc51e43a5905e19920fdc1fb0749037e00e80df0402108a06fc51705c60ab4190840701be3bac331483792ba258c2bf89508cc70cfc17182ad0642101c09640df81be067228bc33f0cc607ec28b466382960ab41f1833f108e27a2290c2ad07c6052c19f815b04021484423812c8a4308043f282ad02b642d490c44a1844e173220dc20d0c55035e18080d701c60b8c47692a508ee11e490d84a0855b0cfc00e824c851f007419f83e1049b080420e4235815e0aea02dc28500b507561f181d883330cfc06b8836825338bc6028cac8103336405d8c4680ff18145ea401d849a020406b80e30332148400e87e1067e008403f8219044204a43e180348253223c450841b0c6226b45f2823b114501fe010824d0cc602040718199051e04a4290801d02961f8419f82e3055a01fc11a81d507c228520eac91f1ab2075459189f916d108d6131808504223854476407f80fe3ef4098840304690ab6010866301ae038c19f82cb058e0854468841b006a01fc09882ad08063562156c0d701c601c415685930f31106e44a888f14062282126c0810602038c19f82e313e2196c02e858b0b2219dc2c3841b082e04c4105891f00fe0b1c12649f1833214844b148d18c0a2ed211ac263176a0d520eac91f1ab22b5c1428b6881030cfc0978129067e0c0c30980c50c9a190c3068199117a148400e87e105c601d4042808100fe04b420188d11d2e085411a8b31004200d20ccc12903f6037c3ff81988253052c19f812901ae037c42381f513e207524f4c2010259247e105822c8a4308042904207923e27a4589817f040d27a648f8be08a43056c290828f0fc9148619f812d02b6052c19f82e301ae3bac2908ac913d2356250dc23917c928564a8895b12a6258c501c23902760ce4318922493fb12342cb8a7293d3211c0fa8b5b03a9279e4fe8a1506fa28a2123c9e706fa286c504824713d1279e4f389f51406091e11c8246947328e46f68dfe94731a9c3528e26946f4aac2f849f1810604c200ec56d00ba00724f7c56d0d8e08b4758842692df25bc4f889ed0aea27ba4f8c58123fd25be4f88a390aee28da0eac3e303a91f0e03f8a168943128434d862a8f3f19741f28d58803b25bc3cf82d1003a089c90a87c293ff035c95288ed0866159a4b7c7c30f3e26b44b78581130715e44d9496f92de25c23e1c79f0f8626b44c186c6935b0f8432f82491ab1260e3e1879f0ada0cfc171898312e626dc4ccc5771369260e32f82db1da11f0e0a58999135a27fc4c1897c83ab1f0c0ea452187c6100c42387e488af148415684570acd260e1388982942f080409849ff8f3e00742b6833f05c60854113829110ce24ac51786c71512197c4ff82ad11da115c2b385690b4e29624ffc01d029629bc19f88bd15160dfc6ff85fb1c06106c09649ad803a3d9432689b08f3f09848608221003a0cfc17184031d1a26b200ec20100391e661c68468803b007413090c0803b1e64296801d042a0b1c363865f0d9e) (ReplayFast.packedGroup 6 0x388a537c84114de34d40bf8e52950f10c4539ccbb10c129be218801f086a00c40909264844b022c26e8f1e842b0854112803494b30c4c7a74a4b81da4a640744a458a8a327a4f9c4cf09d906060b28cf91a4105ce0c089f302ee05ec0b98c56948701ec5664a3f93f23be42f64a3d899e05fc82744bf897e10fa51dc4dd24ad28de2b389f9208928ce18e85671d4528c62b385690a4e1b7e36f85f0945f0a442a94a2d9d363dd2359c48520110d261a486b2849b05941268c7e94570cbc7394181966a27cc625818118ed28a6626817518fd289e82d802f224927ce5138d1713e6321a513cb3518e128966eb8ce5010630ba511c58320892886221864b143b125c258490787c60f8405944b78e22241a176c2ed096e3a1a50dc6fd07f128562b78a04941b171c7f04a0986860b2c20e41db8af6076a503c33b075e1072502c5d90f1a36842ff40a38146279e0b289e69407438405a4a018a1e322a4ffc33b075e107a4fcc5ed049217c24fac54f0b9527ce0ba817b189d27c62948567086e00d23f1c7e30a0127be2d085ec8d770a1c6e046b3847e189a20dc6b30d7641842a784ad0836223a4f6c2fb05360f324f5c2f51ff1177e36584890aae177c4ce49e98ac246b20b2c16502fe359a4f3cd2b02da33ea4d6c313061e0772177c0cd05dd0516187831303e605140ec43bb877603aa29dc53b1b9d266e19d8343045d1f263e485cc911f0a6c5fd47dd8c8e12c23e4c6b30d761e42279c7a71d7a1ea43fd81810d5613cc23985b88e9f02e426a84a920d21e843d38e950e9e3af47d8460b863a0c3c137450d8b9a172c34e852d19f913e62869248827708e409d44518b423a4a20cc6350d02147c30542138fa21e1c8cd84f0814b1a8c20c8f0880cf11446f280671bfe1ffc03e8c8480cf1f240338ccd10ea11446f280a504250cce22e84f88427020c60d8d871c0237e48c581790e5e1cd485d8e6d1d7a14b46fd8d571aaa084c68040a580ce333443a8e010b3a020c2288de50852145428c8dfb1c0637e424486cb099e1e1c3ee8501034a209427c846880cf11446f280a10176029460d845f1bde019c68a84511bca3c346fc40a588a2379405080bb0ada00fc5b38b6500ea015c70a833305223804758852d087e42ec3d087ab1d321ce439690bf00f2223c6c385151bf237ec8e4848b0149223e0af88c31dc635523e4c7ff190911462288463183511463ff8c85006e114439792b51bfe1c9422d84611bde3a9c6fe824f0f9111462288e010f5a11846fe899d08b637ba199c7ff190a03d45ec8283066637fa228c4611bfa118c60d803708b637bc02c90c51bfe1664144888f199a121c7c7872f0e661eb4394845100f215dc2b99168911f43146ff8463183611846fe845b1bde0a242cc8059006e10c404582b5016202cc4478dfb09063e3c3988737152e1c9c3d787fb00f2444c228474386aa0b52199c5d30e860ccc60d474381421d0c6fe8461017637923a1d05f0e7e1ec44ce8def0c6e116c6f24637a0be1d0c403873f006e015c2ce82a9091a18dc6a185e086670284233845f008e098416b82d11bfa37bc1f0806705860c44121909c80cf019c0908d8708c637944cd8df9007e017c24391e502f21cbc68c90bb0f5a42244b840678666266c03343339b0e0ccc70080a108c6379401f8dc1012616841ab872f231237e2199c05f014201142318fdd1bca1ebc6e0803f13361e8c0498087087e0094148852d0665266e1308dc09103140415186c90be1019e090804515523334043888100ce06944cd8dee910304840228aa9199a021c0338def08c63ea46aa8de5110206c428a8dfa9337118c6f28881808a1ddc39e87310f463d345a5924e8d0741f40dc81851101038e34180e2931b0ed4210498395de198459b495389b61202468c03f11a125065eb81d891a30d5c81f48c78c8e125c25a48a38b320a1c7e7489583b20fc42f9888d911a17c2447c5130a0a21f4240888d8a4e159a3e4c2910f92014c2a7805d13dd21d615a91b11281219e355904e838b0d240e244f9852213e2380c701235107d60fa8ff08f030d1c3888b428e9b0f947e8462988420ff41ef81548c4f0fb489346238c82241a1a0c643068112de3f4878088eb03ac07782fb033d0f0e34e904e86ef01ec09c8b8480f701ec3134317822a252203dc377160e0c5c3f08b2f1e9a1ccc3a6872910ce00fc5aa90bb0a5a2acc03d8b3a862f0ddc557847516aa219c09c86150c5212dc186803f011e02ec927856d0f4e1eac33c8ebd0e7214641e1809705060c5c8d5869d09ea2e9218bc56d06320c5c161861d05a607fc5128a270aea288a1e1cb550c4618540ad83c30d82081c4ca829116e111d65aa88670a2a0ddc01f8aaf174a11d48ec815b02fe060c1e18b0090cf219c5dc4377809e04e430a862905c60ba45c087e1061a0c6c1bb8eb50b350dde09c837690df167424287c090d739b46e443878bf20e1a433cb550ffe2d5403e8ad2906b165c24687c0905f05744b047f184c608aa3f0c46702722d542558261008e44d2313c7e116a904e62318b550c4e04e45d842e585ca0ba426f92308c4f1fc4313481f82be069c4a7462786320c6c22d80730c4e15b42b38615061a19e421880531ef221bc435857510e91fc62b68b550c4e188c18c83170fe20ad440f91632362159c2f985190dc9)) (q (ReplayFast.packedGroup 6 0x23122bcc9310af6249a1bdc479086e10cc5194305965e27ec49a42cf8cba1a243c842718dda21da094c37708f241cc23c8081157a22c42e385cd04e21f2421a9257101a04a2138c433086e158c2188b8317121f9c5c54129957a020445885c7025200cc00f8f0f059e08a2094c47901022af445885c70b9a1a3c21984370ac61f2423b843100621c6c09484d70af209c449f89090aea37a4716837b06ea35842ec88b311fe056447883ed1e5d09c63798305120a0b2413888ea8af324c43798932860b10c437985d7119e15dc716412981022af445885c70e3611e42e6868f086610dc2b187c9003e24d4497893b12061bd4489827111d20f841648305119a3b347978579148a04a445345c7886610dc2b18431145e171c31f83a311560b2c3db88bd1196232449a892f13f715e446648cb9c5a0aa466b48bd91d223ac37c88ee91631f2455e8479086641d451f880d14ad22ae23c85cd058e0e8a406c6891e391f2655e808108f210c43e48b89101a47ec5c5480d886210cc5c1865f0fcf155c2fc892e8f930ddc3e443a3874624dc49a86fb12251ede01382c71da51d9e12488728e9f22bc45386f911551c6e47288df0de6238226bc4d70dee1bfc49f46058c0a1bdc37e89428c0b24ec378893689af246c3798914897f1bdc43f43a38746246437c891487471bfc37e893c85830204124c8770df221ea0f3cd0909e104a623b84310062056c09490c71bce05b46a9412988ee10c4018815b030605ac8638d5e810311e4218824903ce38cc6ee8f2708622b640f38c93025230943a78d9d049238cc5c78b8d157e020423c8437086a10cc71782c11c06172c2e692570d120a1451b88df0c0a15dc46e42c19bba10c412481e71c662e3c5c687c883cf092473281e708f2020482441e782522b640f38bf1007632b41248caf15da2bac2198abf010211e421a85cb0b9a14b492b8689147e12fc65841e79bba10cc124808108f210dc01381e71cf202ec2e68ed317ae21d443982c1149a1f9a0f3c433049210dc01381e701263b4c05788731f42293473e89fb1601079e55f807b03ce135c02c803f010211e42e5852d087e1e843d68fdd0ece0e8a26bc24902522b0c62183a38f92135a124c4311c462bbc03e8ddc843306bc86541e781022132094c0810e9e2bbc6ee81291511003e1a9800e8253009c00f808308f210c4019843501261734130900305ae08a44068219117a1edc895408195b23294040812903ce128c12484311975092623b801f006220540c683a301e1079e141871b151104a64658a8905061c6c25181e7025237720f3c1e7157e09241418a891d3a1ccc394803f0102007c018916d245633fc08783ba83cf0a0c5448e9d0e661e940f384a3249d079e124815f03ce2b643a78431033632ec45041e7803e00c404083bb15120a0c74e824911961cd43b2815f021e009c45881e691972a240408ddd052a024a124c74f0866368c1418a891d3a1ccc3d282491b7e484c6de80810e5200fc00f80310e36128c2338c1500b201dc08783bb1a163c346da424985360202094c081052a2a24041807d188502062188e2310e637740948437010210cc52682c511922bbc01380bb015e27ec12487e7960239ea124caef1bba04a4141803f1c0609240bb80970e661e9421f852d086e02042198a4d058a00cc00f92dd0b2509266ee8aef00fa1d3c1488dbe825337744398ad90e9e10c43f38467049204a413088c88fcf009c769808115de21cc55f8e0305061d3c21888cb1b3a309466c8e351eb21cbc74c87ad0fcd232e5778ddd017615b470a48c98ada10dc21888c9119615f42c08927164224c2040c8731bba020459a8b31164e11e42f7843708663cd43a7856706220c7421082d4964f10dc00f802708660b141578567164e3b5c5a2c0871c292cd60408aef1bba10c47178b35056a02ea59ac4311c5e009c76980ba81032cc45778ddd157e380c1418ad90e9e10c4013856d08ce2cd47698080966f017c75c4081810202ec5818d9d184a1ebc3988f58966b3774233856d16622bbc55f8ad908620a8c15a80810176121c5818c25105a3a3a598caef1bba11e421885551fea17bc1628b310ada02ec7114b3195de37744398431119202ec71748c9886e10c42ba85770ade233c59088c8965f15d42bb88ce849310dc00f802708663cd42b38087063a092490e82d4964f11e42f78931058a16044654b218c7e28ba302c6051eb12c4e120856a960321b42eb887e95df2b646524adf803e3b3256cc7ff1bb92b3649488c90b0224aa564c01f1d9a0ed404d4aa990aa0db442c476788f22aa207bc23901ee1d9c1284abf886639023e4c479052a1f2255ec4791e4d2abe1418b0c955347ec5f44a8783e602ba539d08701dd29be2c5822e8e9f29bc61a8515150e2a243a781e10862007c0188aa903e607dc0758a729553394c01380af08ee00c45e38bc91cb633ac6528c5302b605b40a98d70950f1d3c0c88a868e9f2abc5548ca482cf059c3a74aaf894629bc21884350866388c7208c3500b212cc2588abd02b6064c5574abd807e10f43d5872d003e00c47cc90ae955f380c01f843d0f561ce41428096955310c40c884b294df29bc218801f194a388c72981911ed634d494b8d708e9f01043a74a8b803e009c93d4a6f94de007c01381fd010e09846ee4a898862) (ReplayFast.packedGroup 6 0x2041d180b5122a0c0c17e8377059e1914324890d05de15fc2b885c6865f0c0c07b815b0862007c018836b01e2191c5c282ce860700c407b815b08ee0d6c0ab80b5010210c41b2891512361bb448c839d074e0cbc18143a7810202d41b2891512361bb41b58918873b0e7407b4365810202d426b87e7010202d426b893486b703dc0ad80b50252020400f803106ca135c1d983a70d1e0d6c52780f1019a24d21d9c081016a22ac1b2c0f702b60eac1b242fd81020bf405a83a2875711dc01881570ef6054a1d3c80d0df61bd44a142fd8ada0bf41b582ee873b056c1e5436b825203dc0ad80b5010210c400f86c3077a0dac04c8a770dea23621b5c2e30c920b3c218801f077a026453b88e485df0bbc197c0f702b6007c01880f10c8e10c421a84b085df03dc05a8129086210d406688f3065e18cc361836b156e206c3be82ef0972242a066c081086210d437a84b901ee056c0948431003e1b0c1ce80cd0742026c14743a181ee056c23b803106f6055c0de8782873b03dc0ad8431003e0b2c09484311a461b0c07b815b08ee007c018815706ba0eac04c828f18a206f414491a911c90dee218815b003e0b2a066c923019a23fa1adc6490d1e0e9c35f42fd886210d43ee81290d86020407b80b502b611dc218801f006224d426b91b701ba19240a980f105fa0c0c1d5809885fb056c00f803101e210c40ad8477003e00c40ab82cb81360c0a160c0cd1a4109b637d887a81ef03dc111c0b510b904de2c8822e81ef020407b86fd10e503de420887b02521b0c1e0843101ee29dc42640f782521b0c1e08ade81c712ec11740b581c602d40ff826d0252020421886c3147222ba071c26d016a07e40ff803108ee054c16083e5003e026c100843101c6107c19d80e90605038e05a81ff006211dc0fc815304da0b04111801f01360804071856d025210c417e88eb109a21644288845107a0b2c16e813710922c7419b80f685fb02d40ff826d003e026c0948431058e0dea160c26d02521b0c05a81ff006211dc0fc8153003e026c100826d025202042188a39126e22bc4a182070de603ac3c0893c84db02d4094808108ee00c420782c1075e0ed41ce83b702ae09b456484310606371c45742c1816a2b7c207812905f909b600f8031040203a205ac0b510e50926019801f068e2aaa05ac129016a1b0c12480b50252020423b8431003e00c456483b707420ee41d9815714ee1c6c44886891402293c07842498a9202d605a9087058108a623c80cb87c2287a05ac081049208a406580b501c609b41a3847908ee007c01886771686183c07785910b0e17b4751835b08422b240cd850b157509b609480810862387c21885f71c4108a61f18347019602d40718033003e2c3c095831f04da263411443e381960d1c1f183b5016a038c25b863f0fe10ff62d888da87c711dc1f180b50ffe067a1f1c18b031a10841fe83df1b61032e04080cb003e00c41f180f10c4609221f1c0e308ce04aa065c3cb02520204218801f006203a416083e3140222bc44c88830f0222840658d210d46348a1f1c3470cb611e423b8031132a055c31484fb073a1e4431f88b28797007c04d40b5810211dc218801f0062108c1e59279075e0e741db8157016a10941a383450e9e03a45648a00816b11e4218802707c20f941f185f1016a1f2447488f10dde23ba1e5c479086e10c401384330796109418e83e107ca0f8c2f880b50f9215ac47488f111ce175c6e643cb8846038c019801f24e90bf64268431080d0abe32380f081c721cc01882af05fa0ee423b83a102ae038c5648129010210c4662840f079617ec6488d991ac6057c42043cb8862233471542fd9dca0204124847901c60abc1e583b11dca04a404084370862009c2198937126a22cc31d86ed0aa60bf4057893b0c1e3cd479883e508ad18ee15783cb0762020477280e3025210dc2188937126a22cc37685531276183c45e43cb81023b9423b80310796055c0a9863b126e24d4376893b0ef7142c3c1463b9dca0b021e5c0811dca1d3c07182af025210dc218801f006223141e5839b01e23bd445943cb81c60abc1e582fb055d038e77282af15920dac094808108ee10dc218801f00620ebc1da839d076e055c3a788c5018e03a4078834504023bd40718cc505961b3c4648c8e81c7020447c8937126a240c49486ed065e18ec49d877b07ca1e2c21280e30f6e249445f48c5959210c418148b38066007c118437b91d62132157c12908f210dc218801f004e10cc4828873055e3cd456e82cb09763b4c2f78ecd11d6235447088dd0aea232a157c081025210c44398905003e009c21982af1c56384c6f485f71c5a0dec7d088b319ae231490e848705460b1c0438ecd184616641438c8f006e205a157c081025210c44398905086e10cc2fd85f91c620dec45988c508420abc1a38567165e21b2482c1290862331443948c588f210dc219837b0bde231421048eb9bd60a2449048cf925216dc49b46cf8d9e2b3217ec437086200cc00f855305fa08a2203c4071c3d0c0e0c08302919b323c4648289112123262188d9702f23892462c3110acd22f6285835a9167007c0138201168904a621881291b8922c63ee891c8973191c25c48ab89ae244a406c93f0de224f23f3c6f512751f266e682a9198d17661a58eaa8b8f10dc219890f1e6a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10d44584027804e2182016c437086600b42b14027803e00cc06e88450a0e219407d83e5006246a427b86890cba009c1278437086a02d431586450c7a1b3c7a08876816b01ec05a40338062020400f887f10e61bcc2a4887680631c3c00f4027803e2124013836510fe21cc387801f01021bcc2ec8876804f212423c8027005a16242f64027845200c41a1801f08f210dc01384330e0a46a421291791e620902018c479086e10cc1648240803f00cc00f8031044e0ce2018c25300660d6c6ec401f803e0324019825308f2173401887130cc60cc46ec4031803e03240de87070471007e23c8033003e0ebc2e6839b006211dc1d881571592094c071887b05da21046c28c8102be3542071c41303c9007e019833b04a6007c28c88b701c5007e019833b05c606f412984370866107418f831d025208a400e864d0c8615ac2c9801e86b711e425085c8806700cc0de8239909208e443d4349807e43ea00fc1bd003e009c5a2433987ae21ea016c479003e00b40138031086627e44f885ec806706f4019801f045e18fc01383391c2a2a4c0434339837a00cc00f8a6e85db21cc2da884c8437196c32e8712837b21ec1ad8339047e094c2188027086614641d981bd08d21644389865d07de086c58c83490469086e439887b067208fc1d583b3086210cc0de84690ada163c2c883a10732086c1ce863506b61bac176890f122a23cc74387db14550bb631a89d307a624c447d838505d90f4e31a835b0dd6199c509882111ee1fa474343a18662086c1d085b107390c261e9830912690f5e43485b110e50c261e9892f0ae224a20dec08508ce0ecc19c823f075621ec1ad851904a611e421b8431003e009c01883d723f63a8c2f686d7046a1c1c0de9261061217341f182211dea0f34304847503350f8e21b8033003e10d41188f8b0e910c2610d821f05360c221ebc917057d06f623383b3067208fc1d5887b06b611e438981bd0436087c2e48308837b0ce411f802704a60fbc11a82bb1f5e20ac32e808510f60d6c28c847908ee007c0188ecd0b9a0f5c0ab81bd0fca229a1ebc2650862007c0cf81a3038e0adc53c859a837b11dc01881bd02ae37fc3f285b511210c2618483a1925e244c49a8929074223e2184c3d306120e721e9c5790ade15d449543b390f60d6c19c823f0756094c23c83e10e1217b415e43ab886e10cc1d5433988f20ecc2f883cb10f621fc428887310da1bbc7b388330fde20743c68869067221dc2ba91310442215219cc58d06710ece43d835b0e120eca1e5c43708662c4a1d9c87b06b621741d9870710a221cc1e98479086e10cc43b83cb048317bc12083aa87970cd4316835b0dd6150442c83730d5a0fe4434879b1e7a207443685750ccd0ece289835a875716242b343a7a4c206721d1c313064609ba1d0c57114250e76496890d1256284c47a439981921bac43d886d10ee21a442e884d0c5a0cd42db851d0a6e199a19cc479086e10c431f821f0b9a154a198c33111c60ff446f4331919e16d42d9892c84a7094c43d83310ada0d6c43986eb0b1e16442c4886910ee21b42d88a050c02214440482c9103a217419a8e72866310c4219846904c2094a184c5b11cb9094e424887b073208e643b8873086210cc36a8581103220c411c825300ea0cc4234423986b61bac21b8433061208e411d839d10a221b443f8a4d0ba646ba198c6d510461c84410880b0b0218b419c835b0dd61e7430085130ba616c4434858316021c242a0885d066221621ccc35b0dd60e842b688730e221c1c2c3885d10fe0e6443643a180ba10c4019801f004e10cc2348087154e2a4a1cec437086608e411d8851151a21b2129c33904a63c6436a433186620f441b98a1a873319fc1ea8e0c85970c6c165412987ca04a21c8c03b24550e3e21a89528277160409d438b852a224a1c4c42b10dd07ee32d81fa8707118c734437f868a285a1bec389071d07d601f843e83330d140fa40fd81fa06621bdc0671b810dae24d84f886cb0f94941435b8d3a0792197c0371ae50aae01b82aa86070a1c1cc42fd82464a42178ce951f710bbe01e923c84d301ac13442cb86260bc2160c4291ea90a3e32d855e84e310ac894426d88f63a2a124c17b200d088e255906683cb02043b380c909760922071c0e310fd06f60de889106fe235a0dec39106fa2272064c0c910b904de11e885081c7038c43d8271010104a623c847706420f7c1eb40e38066007c09490871806038a094c0c901022464377891281ef1fac40740cd87e221e2064c08107e60e8c019801f210e03242c5813681932a2c70a40b5810202d4064860504450326066863d019203dc0ad812908f210c400f86c30d7a13ec16540c984da033407b815b003e00c406440b584da033407b815b003e00c405a80c981e2188c07440b5816a06f406488f31232033407b815b0252020421b8431086a28e41e38f070c82242c27582c0837b0334094863d0d121af2064c0f702b6007c1368031019a032431180f107560dea064c0c901ee056c136801f006203a409484311c3e020407b838b04da056c05a8129086237b41d083cd051e0a4c6e340c981ee056c136801f006203a405a8431111223f40f280c90706344c68183c70f0606f41bd426da10e033643b82ef060609b419780cd05c61924167426d85de09b404042ef816a) (ReplayFast.packedGroup 6 0x40a25cc53d097111d602784748cb3196475446ad863a28c2081c32302050e06046838084cf421c755826704551a7e4b1857b12b90d0625d80d906811a360c1904e8c23184430f86c0889b0c54192826e87b30fbc05940db8976036c22640cb81960f6233ec67d0d1a1bf437f89bc8d1b268437c89a289b7136c51d468b9e1e3b8411546899e1e3d4c115467f8372054a2c1c5830cfe1bfc37b89be8cff26dc37a89ba8cfb26e44db86fb133d050638c9220804320ac0a08ef6803f008400f43f187e204a233bc03f1649115e22b906b0e25160e4cf89a10de6269211ac9f9046a17c22c0c58301f703ec2c0857d13610f664fc82bb0be10e164c383d906e60e144c243ed87e20fb42f8437d8da622921bac67714a60df4535837514d919de1f98a6914a503c605f804f1a7a03c2333c057091647e439d80a68cc71a641b14657822a015c62e464d8d6a1c62321c82b02820d8a04cc0490316026231fc3f1235118ee353824907ea06944c783948c6b015c0644633928202ba318c7630ec21d5c74c88268c5f130c40287128c5b069c3aa462982da48cc81d4623852a10241694607809e0bec0c9811b23e918160b38dc08c07011c0908f5d030a3ea40dd8a0e8c03134c50845b7890e017c2db45e385d20b8c18d830d162917663a685f08bab1a7c27845cf8a5a41922e6c29b09f200bc5fd45c7837208822e1cb9f231235122dbc1a7059116d626785008b671b7436b851a8b3f030405f84e48b371a2438186c08b27023405f80348b1f1c0c8d4458d853a14fa2c2c08d22360c2205ac0b51c3d109e213858113310dbe106804f011609a4952822f06de036406d841a8b0725c44b6857b12e5127e24f80c48af3153c83088c70b9115ae64d8c8b095231522afc03b10ae10fa2adc31d1df23a8a29fc54f1d6114de2d0829b13e9141e8c7908489f7023405f813900a60a3417d84eb254a14fc8de40cf851a033a27cc2fb032647da072c0e5045d0cb63c7832c89d70d7c8c788388743418425784ad2146153c1d042df952a3b4a16ec2df05b9088e2d091fb0445135e36e80f2897f135494244bb8036476a122c5a5048912e62d191ac846308c41d1833c896f04ec4f843af89a60eba255c283042511e623c8ce0894330cc0418ce8893714b40fa44818e5e49da23cc083185511de15a8241210111c621587470f5a175222bc6af0e25113632784b4886f1cbc8e4443583060972219ccf5033910c68a087a0859f017c16744218b323d8a20fc7a120d1106e9469152848b1374184416f82de0912209c29b1fcd101e26e85a906110ff614d923a87f3027472e43e5822a315211ec23d0cd21f2c2ad43e39bba0fd46e043dba2821f3a1ebc6ab1f290f5632b865908990f4e0c583cb817e35e419a42dd85ba09fa1d9c115110d0ec69168a85203d0ebe2cf87868757435412443a18536106c2e742158676139200fc01f0429089600f8224873b007c2e1439b803e41021ccc01f0ea50e0600f8df686df007c476436d803e39221b3c01f21910d9600f8bcc86c3007c41d435b803e3de219dc01f0d150ce600f868c866b007c6ad4331803e3aba184c01f0901035600f80d4843b007c10e4035803e00d2182c16d1a89007600e9034860702cc03483f103b10bb609d8566859f3d4483742c9a07a4082129c69906cd092e23890fc848b167426a83530ef20e22120c65f239908e61f28705235108de87a8a028453153c2e8401d823a0072110c185108d08660d8848b02da432a0f2cdd303bb1ffc64d41db89aa3e120b0c1610605042600f80bf009243b40a98d7903ba26b407f8109215e0d8407441bd80be121c7ad80032199055e423902909c63dca09dc01f048a092c01a4137803e0fbc3a94129803e3f4469f86e481f726bc2bf89b681c700f40b2809681bb00dc7928c10819305e410c40b5836e34c2040c3131f6d00c6618802d9b56045469840278b3a307a00fc02d0102009c00f885d10e600c437f88770c7a0b3c186927e806300b4040802710ba12fc439402d804e007c23c8437086a1bac3858703019200b42aa85ed01ba0cd407d82e30c9204a4439887f16020f5401883f9026e18ac33e868f0da22164419836f103a213405a80e2826f2d7c5ef8263046d04a62aa830504420c22018c79710621e6c40e80c907aa037419a802d003e1bac33386030c621b442eb803081f7007c381887f01ba00b437580fb10aa04a4419881d0f8644c2094c0c907aa037419a802d0aaa007c38186eb10e62c0442c85750da244c46c7860710320e043f5884d0ab6213c09b40fb81920374375885506da1ee43cd877f0bc5037600f870b10ed00b600f870b10ee21cc07d802d10da037409480c9003e1c0c375887f10aa21241ea91310e1a20841c08aa90eda2134427813b10a104a606e865f0192007c38186eb08f210dc21a83cb0b0a17c41bb86b102522154434884d0702076a094c0c9003e213c1628aa91b81037600f87030192197c3248437086a0b8c315868f01ba19f4375843302522064418887f07b61b4470588508253007c32f8649086e10d4171862b01920cd437584310cce18c476e8860805b007c381802c81f7007c381856d005b00b443640e3844e21a206ec3d507a22422064c02710b902d631785710ccd00ce18a83210839009e00f8431086a1f7401340318862)) (q (ReplayFast.packedGroup 6 0x27bc75187010b9106868d4863f063e0c3c09782028043168444e8a3f0ab6222409491ab044e087c04681a10042081c45688a5113622a444b837d0df230da465c88b1d9e48b2129d1d704a60c22464c48708561d1c2ca83568abb184c2ae400f834a003a40bc4870b320a2495a88170e5e0a8c1ab82410b52062a463c59905123e0a423c59905121a8c2fd8f82814b17ec0524607811a061405f8607258a0f2c23d84e310ae190c29484b70276211c1cd8072918b450456d4607811a061405f87530676293c79c44f9881e0a3430388908803048402781930c0e0bec27c8b9101da292c011876f0c8e10043bc478f83261e3a45fc69d117b0a548d548b7892e40e20c5c7ad06ae296c23d818a873b023443b839c91671a8c2fd85b8916300dc35585bf1efd0bbe2fd82ee83eb07d41418eb2915f140439745398b4247ec29c8a3e915722840cf42bb85760c7c03948a78b42141428583091e7e4562450c5a11d620f042e4489d8b42222414d91aa9133013423185a101120c248fd8893245a116c7a3853a9127125c36e4215842a0c22448c2d305ae0acc1aa4889947e156c8d44887891630a431a8e428dbb490436e84b4910714b483a450189163a643de80a90a020a8c364915890ff16848fd838b052a11fc42b91ab0c8a450a43dc69d199d21e676b888b01dd13ae0cf87e512b1098619885a7031a2db427540cf84c2033a432c33b0aa11dce2898ddc8b6f0d4c2db46998b52169c8c78448838b137c82c8671104236340e244d78b52135a283c6ab0d4621ca219c289166d0f4e05b84748317169c7d684bd0a0d054e0218433216904260bc8a28813302640c58197216a0f4c05f818b009204243b3921915fe054a1e9c19707a50ffe2fa89b285a30aa44e84153831602fc0a9866320450b36047817901ad019604a8e910b7500163f082610522007416882d710ca194c1ff80650599000624682a913fa0a2400280010ee518ee2b6852d158a18ea1f0c2d105ae0f8434c401d809e098400e487789c2138c92b9194892713ec82c8327062a04c200ec2d705a20f8424982c3064a00745a0486587c2124c432463b8a5a18ec02e822a90e734a4701486f85221e3213dc163034e09ec841486da2ca1cf48b848698142100e14882611732496416884150806219449c806580ca0b0a432c2610522011c825909c8f230654149809e8d1f1a3c35e86470c8a1e42430c1951415217602f87c48aa3014c2a841098316042242cc0750e21003e0b5800e90933b5c424485788f633ba426c6151099040e188810285970c7c165485589c2490a31dc52d0d8d12660bd863a82130234084436f8c320dba06dc49901b5214619d86bc909b1834309860f095e27da416c88b1d9e0e322a5c54b095e40620e0c82d091a00dc0e0875a90933c3c44580ec908b0a2c04b484393820dd4701484188be325241ec7ff18e920ee93787b50e8a44ba419c7ff1afd20c63ff8dd287fb15141fe482f8cc22b3a413c09d18e9208e0d390ca904306340674279831a09e2078c18d01e10b361308047010e04b4146826101060c4418784090599194e18f86528dbf022436f481ba3c2325224ed277102e001482e4071893a01c2406c133096a16ac24b83089017137c1844805900a34ca17ec0af002e0bf2402c1151b591fc662a84a9193518be7288f0d1a650d761ae82208a830a542a086b90c5e046212cce6d04b11fbe2cc914115611fae15891b8826f197409b47e986a635d22a3c5990a8d095612a891e8fcf039c25947dd899e1dd23edcd8906511f0e2ce87c28ee71dcc05346df880e1b7a3e6c5990512459a3dbd0b3190915062a088430d720f223acc3e70d7d151e0b184d5050e151a36fc7b713ee405425786df231d093612687588f974a7422c47c98fea3c0a3e1c2a9162d1ee6398875722964622247c48f02fe2ffa34cc4930731076e0d381da8d2f1a5c34c479d8a961e7235fc3630d2e1afa3dbc4ad09811e7685185848f3738041258d6e8f2f0a2c76147919a822fea3c7c28d1cfd151e2a383d68f1b41842a78df487a7137c1e9478b899e34e22a3c3531c09092e143824a86bb0d7476243bf877e0a346bb854504c6151a34cc699061103c617d80f084f30bec51386711af22d0413c83288eff137c61d477da2821cbc940477b9efe11cc7614779808e095c043476d89aa05b48f5903a81fb03f425d440188020f1c1f48cd08ecf42bc50e80ea895712ac39e4761a4963b623a9c6c306be1af23a7ccb7049633323a4c40b08020ca239dd04d24dd1c863a292088e372d2404a4421884235322dfd02b0b7d1c466bf8c17022a3432386c5f51f4d1c163e784be86370c6c18c807306b51bf624586348df701b4813929d24ce01c231ac0370c691b3e0cd882e855b183415644cba20a132a0ddc1bb06ba1b3a376c4cf246d1b8601b924489e712a427990688dbf3eb44f445518d8a3b542a8844884530a4411446dd8a961722007c285001d1b4e7368af88da319845d046a79cde1b8434983088d1b05dc7e443f78f9a0fdc3c446898d4e1a32133c63d04ce1a22367c18902a90de64cb89b906f2262a35fc6631dee023418446b58dfa3772357c2b90dbd08ce045823300d20872010d1d70041175626985d48b6f058c2db45d988f617620abc18502ad1a2e767868a874326441d041038632) (ReplayFast.packedGroup 6 0x146443f837b0d1234d2276c48b0c6a34aa1fbc3f7044f04d4088822709da3c3472544ed9b763c346e985a123f601ec7868d67011a0c241d9c29110ed089e09a8111044e12cc04e803b193a326c3f884cf0bda32542d0851908ba269c6528e9309da1be44d44227826a015c11387ff1afe0ecc8368e4a876700ec1d942278a6231d209ac1350a2a089c088813506ce0fdc67d8c01007e3414866845f1a4904d611381110b4204d41fb808f1802117c23385191a4a3a4c0108eb10506234224dc8d106ae0a0c3d0849b1d610fde088809d18a904d61138111026a34146968d2b05b706bc26788af23c904d611381110b4247ec6008b0718aa02240a981350611089e1138515044e0b6c1fb8f0d18550fde04781110b42117c23385191d26008475882831222234471b42db844e0104088809d0b422fbc64e87f11936117c23385191d2627cc0109064844f0444113836705b60fdc5888da50eda35121fbc3671eea1cd475e83f718564a3c60443f787ee3c3422f8e3687ef3dd439785a106ad0b6e088822706ce0a940a98c0f185618b460442a586ce326c633862d18e9089e08882db054a173c1138b111b4e2ea46d242278b9e023c2d08f7502e21cbc39a8ebd07ee392c25482271e650a962d08c0f185a30ac0d78175099e140415245cf813a21022dfc45f1035167e71c88291ac90b6e08882db0b3e369c6db8da48b3f017c2d08a2d1eea392c3978f331d3214b474f85c90546146c381915885b7017c2cf8c0f185a0b6c615459f904e017c2d085310112478485a830902b613345958dd28a6332743f88f0b19350fde74c85a1035e458428082a3099a4564184808d1e423d5a152c4a90f421f3c76c82278b9e13d20e8c5a114ae222483a4135853a21da088c1111c3e044468f81350a2a089c0e8811100ae41dc6c941d18222371408881d0836f0a940db41358222347c088822700ae04d470d8297191638648e4817f0e5e1ccc39a8e990e523af48458f090546388c6e291c520390a5e3ff8dc483db16fc78141b7a26607b41fb8668826b089c08880391b260ecc70d4111822234c409a85150222089c6d591211c9d04d60888d310222089c0db8135194106de14b8e570076376428c8e650f22393c0db8a6713e50a5e01d8dab0766395a088c111052e14c4686455b8a2634d2298c31f18a90a5e3ff8d0c847b0a5c21e4111844e044411e86050ebd08f62ad8515044e08f4890883d1afd08f608882271c9a3b243d5872d12ea36920d5c0931ba504462ad85150ada156c27b8227047a044422e81aa81a303446a641aba242367a088c03b0ba606ac8348b39167a1e843d58e9911921cb426a8110847b089c11e855a82231ddc74f90bf022247e211ec56d09ee174c22e8da51c6e06ae243803b022a25d48c387270e4a06ac3d18e990f5a10fc21e8e9f14b64934298823c8ab7167c2ad8d2c8c0b4b1c764455b8916167c113803b00ae156c30280c90a7a3432302c59f1a55156e2cf855b1a19167e3028f0d0b3e392a302c59f047237522cfc59f044e1d2c02b8a2d1ba6018c6d2459f891610a40f284cf0b3d17b6464841e8b3f10c4834459b812637522b0c45d192914d629a8a108ab71ffc62a42398ffe3272113c239044e308218dc7f51165089e11382390142024c60b4227844e08e460b4227844e08e618d8dc50636387c11c831b0ab6074468f8e191b26119c28c8e1d05de388a2adc1d108ce384470e8d1f1c32017c01e8a2d1c36144c29dc8471c450bbe2cc828905dd0c6e18d853b063e34322a1c48b035e133c44091608a7b34c40318d048a770c6c283c31f088f3c346e943ed88ce375a1becf0d1c6d0c7e0508092863708e418d8d0d04720c6c6ec8239063e0c6c1be8dd3008635fc5bc82990c0a35321becdd31df6478c9308506863f31f418dc31b0ffe31542598c9b194231d43f884670a32327c65285330bf61a8c3b08a7b14fe165428a888886371ffc62a8c9b19421fc40ba90691df61e9c64e8ebd0a2644cc65242db89523c2a163c28724b508e611c845f182d0ace2898c34852f1f54899423988be08e40508093184108e622f82278ffe2fba111c5550971068603985c88203116c2d091fb088e0c6c29d40738b42150c0c3401b8a3214542d0908d10ae116c2308889003622843088dcb0ace0c748d4401b8b42145428c908d08b611844448eb10202215c2948463067601cc00d41018e9a0edc11340739126411c7ef84450b3e0ef42c9813b01d20404039401ba18a146428a845b0b4211844448eb10446118c80c84490342006c8ac89f91b96292479d8150844f18446e54187947e156c09440cb96fa146428a81910112168419d8b1f1e3a190c10a8eb11ed6061c5bc82970036032c0a881a107da0aca065c2390195088e427878322b1043619d85a123f60a547f68377163e3c447628215030a03b2072cef101c901be111837708d216848fd854d0a7a0a4452b859b05ae22442f68e89017a01bc08642018b42080475885c9058e08e48ac42018402146411342b391724562113c04f0a9a292c17d822723563c7476e90970675087e14d83fa8237046c1019075044611a428c821f0c7e295a08dc3770b4247ec08d812305b60a44169421f86ee14642d091fb22b227e42f682b31d8a158420d8edd0c9618ac52b84f9163d081e2d085870b16))) (q (q (ReplayFast.packedGroup 6 0x3ca086c0f3000e018c6e8805f01e6001c03185ad012a108428a843281e700840038191021a32842d08c9500be121c04a8c671936145426a8c9d01e606c483786c90fc504360108007032202546338c8b192a017c21485991ec6033628a8c9c812b03346e880cd1b8a03340ab809509363762066c157012a001c01081ab06ee218c2d0808d0612146442b84e109c621fc06681d1026a27e429c85890b9233b408641578042001c0c880951942168464a80f3019b1684046830909c6218c28c80cd0f06088204ac007012a055c70880631ba1055e0038157090e0254010842b10c6386c70c84cf051245043978f8f0c0630820abc095000e018c01f8487085600844318dd51ba6133c46240958042001c0c88c7d0042001c4318191193a326c2678c951916025464286ab190a121c214913b050e1fbc39e85330eee3a7c64f81a50546098c0ab82d4812b001c010819115ae2b4c27c40078426001c04a83a505b6384471e8d9f1aca00fc28981a702be487c72087350eca38dc26a8249209e374445f8dee85b70fa416d8daa87d30fa401f90cd093635b21d2c09504260e9470885ad0142024c6e843a58b5a12041d283e99c3206f46ae43a58b5a00fc866831f1a990256003821306ce0254102cdd903570c7c70f4095800e0d9c10984810042001c26f80bf042602547088e3702f2479439b87350f261d940d58def051612642e741ab97262e5c26f83a50ce20d441f481c921b63744102828d06aa3cda04ac2130042001c26f81ab012a37941458de50426008470c800709be02fc93b87370e6a1e4c3b284990757144c71141ab8042137c01f809500be121c1b3837b02ee0a2c42290cb0e6e1cbc0d287931d321eb416c80a706a2139c0d58acb0ef6285458141ab814206aa04ac671034a0a241d540078426001c04a8dab1b3e0b6e24d8d92812b001c10980951c2238f471c82db1c6d0256255803f09360252255ce1f1c3612ac70c409580be121c72b80c91c9d001e10985ad0902028404a84fd0426001c268c59f1c21001e24387770e7a1cc496080071ab902562d68213012a12066bf831f1b250eae38d877702f21cf44bc8e18812b084c2d683ab06f605dc14580950e5e1cd474c8ebd086606bc7f187771c6d10ce050859b1c350eae0108213075610cc70883051c7110ce0bc842b090e10cc266828922821202219c05f090e16b40478671034a1c6c865803f14ed0eae70c8e4b086638da109c4d10b6a084c0448407075636ac59d8b3f07ef168418dc38f06350eae2da82130a86134401087ff1bb237440f28d4d032e13540b183f706f5084e2a184d10b6a322c63a8c951942319c21484870a26069c75d8ca50e7a326c26a816307563214109829518f9150e26885b500420d9c1c08ca089a313443ff8d7f004216d426883810a85173e2898e408a871ffc6e28dd103ca3534214848700be150a29ac5131949134664a805f090e322c2148c75193613442a18c6689a316d426f8021017e325464d8c75191616b42688c8502f614d45f7851309ae00ec65286c3047a013c25183ab034a0b6441583631ee6486453989c087570eac3bb45359936321435585ad08ce327c2898ca50d8629d2268cc9b192a121c645842915a200842e98671034a1ddc39e913b075e13440788bef059a00ec7a5853514a916d62da86050b9e00840508dd91afe37440f28099032e35342dbc5b706f518162da8dd11b8a16d402f84871afe37540f290cf0b3217b63a28152884310a421045cf98fa16d63ff8c9d18ea32542e78ca10b42017c0d7848b219e03cc3a086c90fbe16d464d45cf8ffe31d464e81af192a1ddc3ff8c8b091610a439e91f31935150e2cc886c88e7462c39987290e6e1fec02b828b116211cc3cb430588520c121e9c08f02f23c5c25183d316d50b3e0b6805f0432000c16744e782ee139a298d2b108e622ca280c5a11e9a42ec39a852d1d7a172434e91a68937168424d44ab82f2017c243842b035e133c86784ab0e350c1657c87bd1d32403c2ca8542859b121c02f90b681af023c06b82cd060913b60bc830487ef069c24385130c6209246ee431ba4ae33c2163c6ab058d0a96322875284bb424483a41538852409209aceb11e3a46aa088c4cf0916450481b8dc081a3403c18d402182220344010813506ce347c6ae851502a5089e22e8e1082a744546c941358042034408885a11a3e386c09a8dbb1aba02341848e1909c2138c32b817f2392364c39a8ebd1b8a386c5c2851910fe388c12e8de4826b0344088809d191500860108515022200841b380d11aba347c6108d93026a00f486682a4826b0344610811100420d9c0a98c8a8043034408885a11842347c70d8227191604d422f84670a323a4c0108e191d621724267828310f504d606882271916386c68f81111b2606bc09a8e18854b117c7084227813a044209ac4cf115e4722068c2270a2a04d415280d10222089c1b38cfb007634142878513034e34d40158d2b08d6413c344869d1a2a22f468642a581a204441138b070b4247ec62a8089054a0c220fac72f0f4207d47c742a589b633c2068c227026a015c06885151e1a41dc6d240d1844e14540888135044e0d9c15287ff1afe32240684227826a00ec02b81110b42089c1fb8d2d09da3414695821919f6023418484e109c6343469684cf160e) (ReplayFast.packedGroup 6 0x116c28c8d6d1c7a181c69888c9086d06de6ea82191a9906ae2d68a671d8d062e6bf8dd31ba206f46a641559afe305c6ea86fd1ba5043622d8f4681a303440c58155035a001c2308515182e375c2cc82891f1e1cdc38e82dd00ae00dc39987290ff604343978b571baa06ac6e9415581a206b400384610316116c28a8519036e00dc02b859905123e3c39b872f0e661cd43fd8e990e523af48fc824f25723fb403386bf02aa392c4588e5482ab294442f908b034a0a8c16a85d903fe05546b384351ae106de6158c2f184e30b461a842b090e06ce2678094835722c435086a90355062e0038461031606b46bf80d10512305c7c78057006e1cbc74c90cf1ba6375c6ea88470ee506b6231800683170344003846308c20a242cc818b16722cf46d48c0f1b4a015c01b8f8f108e1cdc39787331b5e1fec38e8729021a22c435086a90356144c6d341ab9d3200dc02b900f0432217c009842f085a06cc196827e83171664144800708c604e4230818b035600dc7c787370e621c7416e81ad08b621340db81c51c6e211c2e741c5806e205c00341ad800e118c230818b0356116c01b8057035a071442390770ab507162cc82891f1e1cdc38e82dd0e6206de003846117660cbc71d41ad9c6e45b469541ab8b320a246158c2f056649dc35185fb1eed062e2cc8289000e118c23081ab00ae3e3c39b872f0e661fec74c8729219e392c72a8bad1162019c0c5845b09f638e40de8d68835730ac61692770f161cba0c5d0771a5903462d6800700a607940c580d101120a647b587ff10ca094c1bd85fd1a9903460c581e50b32001c2308c9f0a2a116c2318519193a3254652848b099e10ac35180d1230614b42518798831707940c585990ffe2d640038d7f0272118c60b81ab1baa06b41c086df229235342db8dd0835b305c6bf80890b5a001c0958d0d0e2244546a68c0d10ca2cb41bd41ab8f16195c3e78d0d1fc645241bd418b8b32001c2308c9f18ea2b4c56b81e50142118c5f78057035606b4426845b192a10ac243851310da135c6528c67031617ec13087f50f6d06b62cc81ab09ee001c2318bef18ea2b545688c5502ea045422d8975192a1c9c392872b090e144c3e88e990f5a1d9465292691d3e06b40db91c68357001c2318bef18ea327424584cf11861cf43c3842b032f116c64a410d8b3207b2066c599232d00862d091fb0b09001e086851500de008408681911916001c22f8c21006e015c0668b851c36386410c81971ab90436066806f000e364c0d583671aba069c086815f0a26388c70c84d50f721d8c1248dc51bca117c14a8c21235600dc1e1410d80de03340d585a1170e2e146458089080e0c6a066c06f1c3e008406681911916001c22f8c21006e117470e8e190a3214ea066c06f1c3e364c0d580cd191604346108037038a35740af81a7012200ac39a846b1d7a386495983aa838b01bc70f81ab019a322c0868c211b262e1c5c280070042386422e8e1d08e637940e28dc4835701bc6c98e1b019a322c0868c2102c31bf470c40cd852e01be09a8515000e117c06681ab02c201bc08d81f51d3237545288d4c823730b46048629185501be0108007026a033422e811b032607fc0f981fd00de41d20b0c021000e04d4066818500f605820d5c021000e04d4066845f03222fbc64e81ab18ce00ec528873d0f46097463e41ab804204d40c88007019a2b4c0cbc18502c1046e100811a82c3023486c84e109c602fc2d091fb009e06d492b87190b92192415740cd819a008409a81910142065c6504135800e04d40478161021a06ac2d083670a26230422e8e9303a2303c1028da883a3168474983671182023c0e888a7217614b4455881f12c625842bd8d6a83a323040e84205a17611b4296824f115620da0e8c883217506ae09a80cd0142065e0498dd882c304d401f80cd000e04340ab85a1002a47ec0b08b3d1676303c6d38da500ae08646a2808d21b2314c0c188770536361a0b0c0cd026a04340ab803f004202840b08057032e13f4460802b1e9a122c39787331ad2392c74a872900ee043c1e94197800e16848fd808d21b2065c5d583b31ba9065e4618e9903e9058661683051855055e6d58c311cae1bf47274135819a04d403d815701121ffc2038dd916b20fda0abc0cd026a04346508c7517de31f42d083670076319c0f284d502c60a442864135819a001c01080a108be04d463e8dd91afe305c6ea80890132065c0d780571186122c86c8d4d06f6079439e8741099a058c16487d10eca49b42784135800e033422f87ff194231d45f78c9d0076230c39e87a304b90336066813502ae430c6eb4157819a16b418f413588ba001a066c429000e008409a819108be326c5f7845d193e3b243d08599201e033209ac10d026a31f46bf81571a9a305c003802108ba375c76487a90f42452438e8e9502c20dea0abc10d026a31f40108dd3182e35fc2cc80f30702375209ac429000e1ffc5f780570b3204d46338f63193a326c22e8c9f1d9214cc3d487fb116614d209ac0210ffe326c5f7803b00ae16b4003859908ba327c299855f049e20841638c84821b117c00340f389163b040a940958bf6450435187c8800f03cc04a8007021a38446ae85151c320b3c70d410d821a03cc04a8007026a38f46b285151c6e38e40b68500826b0434079849b040a)) (q (ReplayFast.packedGroup 6 0x4340138e1b0a3205846c94157859a1ed40d7872d0e8a37ca086cb470042009c08681571bae20ec133415788b621bc5d38bad176a1f745cb410d805634b468f8d0d1a56133c0868d3108b634942308d2f05220702086c02b021a1184697410d80561fb422d8d24804f00840138dd5021a374a013c021063e055c013863716a239541df8dfa804f392c24680271ad1055e21480570042055c0868eff1acd055e18f8021021a032209dcedb01f50436246859d0bda417a07dc29517323cb45bb40c98c6e2d4472683bf1bf102a60008e56804302a401080c91c4239642458bc1178a00ac699803700ae028472882db1b6636b46b780bf030a03ec7008edb06be1ba46ed8063081e398c2a0829516ee399c5cc86530b063a1477040fb97862efc0c18c52819302a40108e59006e032407d8d6e819339440158d3300ae39642458037019236b40c2810d1cc600a45e28ddb09f6380443286ab255d043672c802917822f140158d330a96116c71f810d1ade394483083a1095a38048518183061237c41118718821b00dc07dcdb31ca1008601b802101f635a47258b9f09aa1cbc003845b119238e207dc0210276001c01b810d1b6603ea086cd67000e034401b8057060a06da07dd0c51ba5008600380fb0276168404683090142055c086802100361722086c0510219055e09d85a1058e001a09dc0d1027503ee06880fb0277055c6ec40fb800e02842d091fb08c203ec046830909c2138c0aa845b0a362d1c02990610a9e1b748c785c9017e12e4952870302760aec2f84155a18a001a07dc08f1182055405081d709fa16844a7851b0716067a054c205186230cc1108006807b4624155872e8057097407d8171007a122c0d7802b007a097407d817d058630ca01ec25d02fa0b3c619810102fa0b3c60b825d01f60b246108f750e5e3a6439b871d186612346168ab5156600f4154859d16a202a40538c1b034a069c0058c09050230e41a8826d0c26153423f42cf80ae097483b80fa8593116c01e425d807a116c003417d88be00f20a0c33b0b5504d6046814081f703ec09a817d1b51076e0008daa82fb117401e4135807a03ec09a845b1b2618dc22f8c0e826b03ec6d6403d81f600f40ed8dad01f600f46cf813501a2001c0be8daa83b703ec01e81db1b52097409a41db83b615b401e80fb08c2028405d8d9283b700f407d8d7e826b03ec01e8c0f08c6001c01e80fb1b3e36b441d84671b5104060008c30807b04d401e810108c630aa080c101091a015c0ed8c41014d076e1548100807b04040ed8135007a015c2318c26807b00f48c4872f1d3204042468b7e85571ef474c848d0555076e01e82c88203040401e81db059e121c02f815705b739440648e58859f076c09a810102ae0b3a0edc13505b638fc0688e3d1c6e0d9c0ed8d6485b700f486682dd01a2118c8b682da860b43146b642dda2da118c61942db98620d9c6044135826a001c710813505b600f41648e1885b704d470842cf9c8a118c4434101820200f46ed8dd11ba60b268d09188820303446ec800702e203ec04784610592118c06382cf0336001c05090d10a261b3c41f811508a2040434f8c2e859f066c05084fd03ae253a164c0070b42031c163c08d0af20c2209ac1351eea1cbc74c912f06f90b0e7ba872f1d320aa48b0413581f610e409a80c70c5d0aae26781af0f1617748b04219a41626ec1f98f29238619f2101ce570297018c70d40fb81f6052c23082031cba03440008e5e8297086410180071c3e000471040fb8432080c0a585190a2a0aac22d80fb1c9e38f472b817f239237c4267872f0aae232473140fb81a203ec0bf8e511c6e394c72582af8b2e17d42ef40fb81a215b4236882d01f50aae01e8e231c3e386470d86a314790a5e0008e3c84ff000470f426788b6374210cc2030a0d07060e0926e81f703ec51184268407031c1018219000e18bc71042198406116c10c851502ae41842a78291045200a428c82670c8e0cec3538e670d82103c2c14219829637446ed817d8b4214dc29f835705061cbc608817d06f5080e0a5820308b6118410c826117662ebc15591c91c99098641d8dd08433052c10c825da0be1cf439f87310f6247244ce8e36843314540a5803d018e39541548667049e1464830822925721312101c2030666111c6e242038296080c6e286371bad080e0a580570142145428c81bb0c6e02ea0ddce1d1c36388c154859d0bf20c2a0a5c0a1040608640a581ad08c6100c6e2414b843206ec0a58221982e4314619414b8376052c01e8c170a2a116c6168c2700ce10ac3fc8c2a8377080c610414b8406308410c8c17052a27d410c8c1708b6309c2158b77052a2e6411f8515185a02842ca847b0b42052c16181bb1811086611080d10432080c619824988c63882110c203044108661018219044330c42318e1e8433080c10c8c2108c20e0c6618c2e8433119c22f84631c22330c70e421388c63712102c0d11865080e1018515185a36dc6154203840608146e984671bae117c834873b1ba1081618f843900de21a2101c43900de394428a8db71cb108060c1886683eb06e47b78683030a103c1ae820283db0ea4594819a83a301b491f91b1104a29241b58ef2838b1184003415781a2001c23180a100a6431423087ff1cae30c46508057006e393c0ab84cf0432) (ReplayFast.packedGroup 6 0x2a010c4d52232200a005c001002200ac65182a919421a8c2fb805718ea12342cb8c850f6e0fd4143824b0fea00846338e991d960d4489c877f001602aa014c001019e3154008802b194632842cb8513194a17dc35180f1005244cc3eb87fb001a16e464f852d04c64b4c3db40f18002033c62a80110056328c650859700ae31d42468513194a09ec63384290d46460c266843915ae2b4c0ad817b200235e464281c918fa0a3417d905901e20d541158ee9054a1822067c00100ae31d40088ca1095201040ba8513047a329202bc00100223284015851500ad03363f68c9480af14640008c9d1946329436585f7043100ae00080d1194100a60008c7c8023000463e8001002205546514011800216740148c9d099e00ac5f78333193e015c645842901e631d428c8ca50bf2004202bc0010666327c0158bef0052327456b8ad300ae31d432b80a790de315202bc001193a116c64a838705fd00ae23380010b7e00a464e84cf0b3a327c215848d227e49ba014c5d30002028428a8029000a2fba014c0010a2a31d427b802915a20aa424680a70e7a1cfc39487b100ae327c2308c8b0056158202bc2a900521234000851518ea029c39f87b1133a325402b80c988b6322a02bc2a900521234053873f0e521cf43d185d3000200ec4ba91f9087e3154127804f052218ea015c7a3085600ec21f924d14b60e441d7843d0a3a044c32c40298002015c02f85bf17dd004e3558287114603343fa801325bd0046246859d25121f0a006c53324690026004800d091a0044004c4d50b2e1234436883500121d745b5401180223d6a013cfa5028100863b8827c803b10ec3d7400180520074010802b019e14540008d2b01ea3412000c027003a008400081010a2a033c01b8029091a0aa482f87230e7a0a14398837b0b86462c59f84fb16f6364c31b8da8804f009c0008101019e00a45d28ba71ace032408640278056055c0138d2a82af033c01b802922e62e7a013c01d004200040808515019e015c014848d174a2e9c6d28027021b21bc70c4101819e00dc014905f0e7a1cc40ab8101173e374a080cdd3019e00a482f873d0e620074010918b1afe218c6a640cf803a305c00e80210a2a303c6158ab5156600ac6008029091a174c05082a90b3a127468e8283050a302460d804f011a137c05f8671039e07241aa83e0804f057c0be400180520004080810d003a00840f08029091a00ac0c58037019e2edc6988bbb10c635b45cf8731004d062e014801d004200ac6008c3110c6018c6048c2109aa11841c1885d185d04360678dd882030074014810100520434000c0011c9d043601481db005203d68b9918a819f0004014c01d004200ac01480d1000e14540678c311b5602a402b80371c9e116c0bc918b1c7a1cbc24390cd1d32432c7478d6d034a0a8c04684df05b219c4230840710560d8c35685f2819f00a40aa8029000e034400e8021019e37641b3845b0315033e00e8515004100f64238e50805300a471f8ddb08ba397c07a80cf003a0084050845b1ca2144c7108179012642ec236852d049e0a443458580805300a42d680a1007a38840498dda807b033c07a8037005243346b784611cbe376c00e802b1a6603d406781e10926019c2398e50805300a408d8e6320c200ac69980290236398c2a58bc5178203d401b80cf095a428c01e4029819e03d401b90cd003a0084243842b177e00a47288d6f23ca05e4405873921763c5c6f8846d0b2a1f0425284a70c0103d600e8c32819f007401085151b5900f6728805f090e00a416d81bd0219007601e80cf035a028400e80930491007601e80cf035a00ac69987e101420a4400e40cf88c603d406785d3007a028400080051c3d03d62ce82a9019e119c22f84631c3a384402f85570a32388c2fc86b2819f00f406780a10ada02ea067c45f0872174c01e802b0142033c07a8d250c06001414b40f5807a069c0d880f51b5106c602f859d055200fc24680a10126155c7ee80150d661ebc3d987b50bf21e8c6bd88070e8a10fc92785e5241218e429784910caa0f720d3c5d3007a02840f08005063d033e01f80cf034e433441d8d6a834f069c07a8d44834f033c0d380a101ea13f46d384d902c1033e0d382a9007e10e42e9803d0056359469284d100b6367c1bd819310d2033a0d3c5d3007a028418f8515000905f601f882281eb174c01e80a110d2024a01ec213087201bc6ed803d1a9a03d46ea81b109b2117c6e8816185521c841c440f5807a35341098515087201bc6ed848d1afe487c0d3872f1d322ab201ec213087201bc6ed8b590fc2055c01e84df16a203d41bd828304f100f6109843900de376c0ab803f08be374402f803d1afe3d74251843d0f421eb47ee83ec807b3754109843900de376c01f803d1ba5055e0158d0c82771b5c6e5411b800e3882086c80b1add02a669980d11a61009e01b805700561c9c39e8c588043009c60b8027015230840108ab5156600ac600800110de30c2054c027182e009c0108c2d185600fc01e8c0f0056300408d80bf099e043461885d3014204ec054410d885220d460b873900c6479460740a996a2306a013c10d004202a40108027021a00dc02b848d005609fc230845b00022edc5dd8e5d1c7a26743ad855702ad0436013810d08c20ccc6e2410d821a009c01080570376)))) (q (q (q (ReplayFast.packedGroup 6 0x33c5a7846885eb064c4b342dd819e0b6e43a8c1685b3022c18442d1859a2fba167c40b0b124a2a145c36718390a0635f81cb07ce02ca007c03f012e016c39b872f05461c7474a800f016501c68138071049109b6296826c837b30840de8c1b050201f45f7428188ca45246049297180106f61668bef182e06f413fc07d184106f606782cd17de0a2c0de8281181106f60678c17037a070415a80b308b6309c2cc81cd037230b48388c0e837b11840de82cd17de060c35585f504fd0b363ff8c1685973fdc05784690592142412442c9820606ee045806d08b62094284850508b21594292413f88be06ba065c2c900f600ac164809d030e032c786817c81970a44164809d030e00dc03a8515059610fc3d58739231606ec06584db2176170c09f8671073a0bec45d905881970b24027829100ea15b406542cb809e0a4416480750ada14b4065c5cb1e4609542b281af0a2a065404e81870a2a05e40658f170596128c09884c11fb60c0485142c98426055a163c16d036d0b0e3ff818684631a8c13f422d846208b20f8c1f103a90afe1ef839f0d7d0aee02587ff0557022c37d42a9820646ec15a85a90b4e1b942b385f2854b11ec8e881b9004602cc0ac83e715e90a76045847b0bd2002c28841a18342145461641a1819e06848e881b9004602cc14e867f02b206243ac429d8342474400b8ab509c208842248ab30f39088623d81b90166224c22185c70b96213c2e441a189ee033c0d0845b0a320a741108029183630d46138c33086a10ac54c87ce834306841b6429d853a00a4067808b044242342ca906109460e0c44287cf230a302214ec47d0a6e13dc28c86a708b611845248563185e30d46198a8f184d088604e8bee83432924110401b8b42146422d801b0341088628c80b108c2116c11041df8a32102c0c98ec505ea070c076809f1dba3b4c52781de85330c8c03482de852f155c1ff41d383a62d4a0c5c09d0315063e0e68b29031e1d64059428185e21c1213fc2891efa3c0a13ec6e303a60f6213dc15b09da3e442474279a4ee3afc8d3426da4060db2135c1151ced07161a981c4815b44b4056863305be050c121803484c30fbc094425da3460f64374424980da1f2a111c2df00d2076434d42218ace215a10cc60b1fb1084e22d81ae840b1ffc01541db8676293a0ebc61322a9073e61f8aa083930ad47d080b319ee01a40e58742838b166445184d50ff90006000874e8383000425041bd800228920ddc001130504fe000813e836f000465b41b1800232d20d7c00119b506b60008bf6834f00045f94197800232e20cac0011979062e0008bea830f0004622417d800232ca0b3c00119d105860008ccc82af00046694155800233620a0c00119b9046e0008cca82230004660410d80022fe2080c00119a903d60008cde81e7000467240f1800233ca068c00117f9033e0008bf48197000457b40b580022bca055c00115e102a630984bb06020312050c55909a6196204fc023002e03a204cc0b1056a46949358cf701663e8c29382d521ea09ac2b340898002338a037c00119cd017e0008cea8057000466440299ba6009e0008478803b040c8e88f05038e146c12f8a5c800f3384000c0071062001c0008c9a8023214419d8968801713743488308801318942d5838e800f002c04e800700161ffc008802901a235340048dda8023002c00887ff1b8a002c3ff801d01a216346ec401d80161ffc2308dd708b609846ed4011801630343ff9273002210e425980a100de0afc2148007001602246ed8dd919120dec15481110d563754532802710150046050843900de002c3ff82bf000e078414e80991d5a12cc0958ddb1912305c42c82d0800f002c419801108c2002c00e802b000e35b402bc04b1ed5001e00e80070056387c214800b032202d469884b3091a174c05084d502d202e4154884b1bfe1e4443040118016007400883f8800f002c00e80110142015c72e8e5f0156001a02bc1c50016007404e8e62803b004406880cf003a397c005926108c216b400581910152034470086ab023612cc25489ab0a321b0a00ec48d0016033c3ff926106f6012c7b5824b1a9900460058057013e20cc243801d0022002c068811b009a145c7b5879a8023002c02f8fdd0f5e1fdc06586ab00220dea065c5f50b2e3e6c2de401d8016064402f848701a216b400e80a9019642d45bc81951ade059c70040cb8016034461987ff01e9007600e8fdc813f015c068800b0196033c0c880f11c7e349470885970bea14cc3b090330d560a0c04f8dee81e3002c0c8845f01e203cc6e280f58016064406885330076376c68685f514c613cc141837b013f065404f40f381a2002c6198c211802165c2fa85331f3640ca078c7ff0015033e419800a8197015c065800b009a03447b5829908b638fc6b28def091a092a065c45b1b3d02ae22d81910112032c2d088990a32061c2e44057805200ae04e800a8053002c3ff8dd880234984005400d801a3b9c764400b8002015c63a800b193a06bc26780110056328c650859702c2325422d845f191603cc5f7400b800200440158ca31942002c6458461193e330c0cb400b8002015c63a80cf18aa00a4251800b02f6058c642883918cd002e00085350002033c62a8029094610a402b8c75002200ac651848d1942165c0108c671072) (ReplayFast.packedGroup 6 0x6c000802b1fee000400281cd01660ad4015806909be008c0ac806d05b21a5c2f484c91e8a4184004402b9326000200dc00109be07347c682e5004601a40ac81d31d0a2aec140400f95d20002003c001050a003a002c08b0003010400084610ada027405581868003001400385150112133c00d8041013a061c01f84390056146402f868900020582015c01b087201bc2258468800b00ac00d8041013a061c2d68007032a05e485d852d20ea0014050401b8036055c01590c50081006e00d815680df01bc0b3821302ae001c02085a123f602740c380b5035e06d403b854d011a04d4163407780ee0102046c041013a0d640c34077a0ea00aa037c13f0ba603c2020c007008208140c34041805601bc020807d08c6055a020c07700de00ac001804102ae084c01b808d032a462c3978599108e221407d408d8856145428c808900be133c241809480ef01bc01580f308c201f40ab400188020002020c7ff0125000600380a502fa02ec001845f0002118c25980f5011a118c03b84f702ae12a483480410f4e3af494781b701f606bc11e806f06ce0cc40b385a30bf2155c2b18a7c81eb023407940bb811a03cc05d80f5000102ee03a80010a2a05f408a812b129617ec0378075000214540958175022a1bac078808d013a0d9c22881870336271c37f826a80ef056c0bc8076811b119c04640a582820002046c0010a2a04ac0be84610966055c0ca84a9062e000a03bd0b5030d00e60bf877c8003001c000815702fa02240158db70585006622f80028003022410980190946120c215800702fa133c01c819523da061c04e804d0a2e3dac76f806f0506000201cc007099e05f40ba8ba9030e027403783db09dd006e00384630175006623180f102fa01dc00c8187013a48b476f902f08c21464296828302b603cc02f8007014a01ba00cc07708c6000c01c848308560234224801900350236046807708c6000c01c84830856006e00384cf02fe006c3be806e811b118c0018039090610ac0468165000e133c3be854f00dd01de2318003007201640038195099e0454231800300ee1c9c39887d12316061c04e806f07ae3b7c0b082930055024e0498186828314540ca411b806e0802088c9db0aea277a080c9c11ebe04a2078c007017702ec0508003040a061c0b380f1023600ac0a9810102aa04440bc814082ab046c08080370e1a37ec2d680cb036205fc0a0c03708b6050450c899c82a714540ca800301e208140c380a10176046c0ab8167000603c41028187006e462439787ad133a084a08dcec900fa1eac08d87390a2a462c0cb40f1805602ec0a9808902aa144c07841558176054c0448205030e0284230807d0a2605520a9c0a1040a061c1448167014217dc3518597000608143cf818681f7022407ac51300bd02ee0b380a1040a061c00180bb099e118422d80f30fda06ba05dc0bb02ad032e0c9840f051a0bec1fd92c50a321a3a05dc4890b2e054c39c918b0056018c0ca40a1805602ec0b380a1000608140c380cb032a21ac0ab40cb817601bc0658205030e028407d8b77081e0f9c10f81571b6e05f205dc00302ce028426780bb01e61dd410940cb817603cc05084cf0006059c3ba81af040a061c0508167000600dc0b087f90852116c0ab40bb88c208140c3856d015700ac05d81568143022403780f5019608140c381670a2a0654001848500b200dc8c4872f0e661ce405587ad0e521e9423081570722493421e83892452044c05040f5819611740d740cb840a061c0b38003034e032c04480f30a2a26743d7873123160652065c141019603d20d3c44b000603cc0658088831700dc8c481791d4906165eb83391da504360868b950372061417e8d36827734dc8dd80b103bd04362e391d103723062068ca4902763f7a067c60f12d1000e0018c16804f144c08182b5016621f4285888c8007034461880030052116c0de4003804e033c0d38c210272000c607810d0315000e0f08003031606b428d418b831607020d6c139019e0ad41208cf705a607241468c090a8e306a0c5c003185a309c0c58c2f0052133c13888010f5e033c65f82a31da601547ee41a780fa0b420c5c2cd03162fba001c003019d062e230827e8007000c0c541a18d2e0da2001c1a10006033a0d0c0cf059a0ad4058926b1f4209040598017034a073460481a109aa144c5f88ac10512204c603850510fa01f416c91f10d3230820d0c2b504822ae404c8c3c8007040c0e982b50166073460481a50482009c28a8c0f059a058c40185470f9e1f6474a873924a6000c9408aa317da362c11b418b8052068416682b317de30cc2fb818a83430344618418b8a2a09ec118410d856a02cc935808b0a2a11dc28c83f1055217c207cc35505ad03460688291182d034660b82dd005204340c58c2101a2303c16680cf17de30cc6168179007e39b426782590a360ccc16d87a10a1a30047fb86b908222b9407c85a5031a26220c5c02901a2303c166822907061a745f78c33185a10ac0bc811e821b0b740868139045241842a7805313ea191c0678ab504aa428c2898fd51a0e1f6c58f410d819e0ccc164846881a30bfc28a81a118420c140c5810d034e146414280d1054e06b2182c029059a2fbc28a81a118420bfc61682db807e0b6c2148c330ff2306a17fc1a1182e0ddc2078d8b22fa)) (q (ReplayFast.packedGroup 6 0x367c036845b236249ac07d8d93054636b422c84290bea12242e04117800236940048da7099e2cfc1bb808300061fb40e48dac820f045c08389cd0afa276a08bc9e1139e15cc4ee41078ade15dc4e540fb800202ac330801d0012131c22a86130c4a03cc09a40a58002002405282b5016606e428d40f781ee398c1c38e3c81ef03dc2158483055e39440d98ca281ef38dc64a82ef1a4903d62328c9e81e700040368ae308b103c61578c94814b02942b68009003a00e40f0851a8197328c03e8e208177000494a851a8157000403481c7015d02961bb8005000202ac05280b3015e009400b8023020620942b480b500121b9c00e851b1fee112444580cb08f6138c2958a4f017605442e3818903fe07f440682ad0c9e25ac1a782c5108502ee00080a5015e02ac00b80b50012040c41285690a363fdc224801d004602cc06584e3149e222c0f0806901060524331840f03863d241e682c50d8e02ea065c00502b21a5c57a40ab8002007405280af004602ac7678825016a0024041800305b211a4510851b019605440c481ff0d860404078900a8197000400e80a5015e008c05582d9016a198c004851b0196000400480a5015e007401180ab0a360b6405a8663081e070c03480831b1604ba05dc01d007102ae002847b0a46056434b85aa814b00040dc80090a35007600080b5001202940e381b9003a02ec28d401d800202940dc80090a360004052833310ea020c05584691fee198400e82d906d6116430e83b2803b00040418333015611a43308ff7001221d4081856508b2318400e40c38ade15ec4f1401d800202940048291003902ae0008005014a06e400480b5066621d4081813908b602742b490610946110c06180f30a9612b407a815b16e642348518bb5000221d404e8083000608a434e80ab08de03ec5d384f5213203da07dc0010da22e6c08f8b9c815700045d384f501561f3c3d680f7105e0a145b140f7933a2f1207ac001016a02940dc906102720ccc43a810308b615a422180c301e60f2c148919481e702740d1833508f6224a061c001014a071c0048875016a040c01780bf01862f6c15684b50266105c194866d04ba115a052c001001202d419988750206020c0018825015e02cc2b48023002e009488e80f3050205440ac8469027203d428c81a30a96153c0008159099a11ec0a8815b0106000c2e585c90a560a0c162869d0e164aec36381fb014a2b8207ac00109c611ec749851b03fe0884224911b1e3a040407840f380020a540578069016a0ccc08180bb1b162a6c28d8001054a27d47fb40f19cb62e8c5f38be90fba2f4a05dcb6109861ae4208821b06a902d600082b1039602ca055cad7014b00dc0f34039800200141bb80a5007239746d58bbd08c24a548e881b903ea387c6508023002e01a40598d3112220ac4557839880730004052837701564a540dc80391d6e397c651846100c63882055cda908c2364c03e883c80730004004808300064a5469d80ab08c2327c5da8e3b1caa00dc0fa842b090a133c01c8d2e8157000494a8597001202ac56b8c8b193a07d4736841f18a902ae0008d3b0012018c1018b871c22221414481f50e5e406c68f40a5800236947278e4d252a118464d80631c31022600280010a2a01d40958009020602941228513059202340ae827d0d9e15a40448967128a257c2eb8804814b002428a8075025602843ff808902ba251408a802d1b5220143ff80090bea145436740a18142023462a40a1814a028469740a5800214540478d0d00120294698851310ea34d436785f91a6502960008d0d0106000c01b85150012143c2b6807d0122347c397845b0f5a009c692899d1a65028600080a500d6341c233800308c2347c01d8515025611746928b0716162c245828d05014216442c3858b1a5602ac2e9800f011a057462a8089128a02444ae8f1712a2257c08b81130e6a18e4252823b1422203c75e87f30baa1e2469a83cf1f810286233800308c2347c01d851502561174692856d1a0a13dc055800f011a057462a8089128a258c04890bb1e2e045c089872f0e661eb439480a11d4d02ae69585151a66121401f8cfb011a057426a8c550d9e0244238872e807f002401f40a58002264c67d80af034a119c00184611a3e00ec28a812b08ba34942b68b091a0a13dc695808d09aa058c62a808901223e244a290bb1e2e1ee43978337022618e425287af1d2a408405089630b0e257c28e823b0f09028631c80590cd61f1c40c8453153e03da049c0011a56023462a8179160e2c2c28a8d2f0142000c03084631a0e2f5c0498d1f04ae1de485d8951025a15fc1a68962814300046978d2b011a31540bc807523161cbc3d680a11a3e3fdc23490bd1a620294165800106da168474085050a0608d2052c0011f420b22050c0011a5e116c692899d1a1a009c699408d811a351a04ac0950001023600085150119025615a82d48127000428a8089011b063c1d340898a2a0222045cad715a60ca2044c19b00ef0024007803e80df063c000405f8002020c86840418002137c16c81cd0a220a7428983eb17a100fe60e80008037346c35d8c80801f000401f800f057247bc289800909be073428a82d9053a041c45a815900360afc35f867102561c444a689470d6a252a01fca41000100ae8c58e4e80370eb483c40098056) (ReplayFast.packedGroup 6 0x35b45de8e951d7a135407c80fb12b2078c09e90210dc2420c05b8373094603ac1bd80ed002e27aa07dc001001235b426a8bbd0106000c0068103006e241c20b83291cca10243448dfe81f3000400680691a0e3e8472b86d31cc503c60338dab00020024006806709da020c001918b128a1ccc5f1872902623db41c8834d12a238f44b1845d1cba15fc85d402d8002002400684ed011e020c001802d0336017a033c06701c700246b64067a52e145472b80010206004c06481e100f610e421480830006003401b853d177a398c4b581df0ff2019a05cc0010106000c006803705124a0439b872f0e3a3a5489b4021800202e4006800902ca1364041800300b210ac01b8a9d0f821cbc3ae871f04ea038a006c7ff0002008443a800c814f00040368825236218cc07d810b1d05022e14880f8804300843ff8c9d014e0ccc00087ff0a2a029c63a800918ce326c0b18ca30b3a040c0e98d070116144c6528083000606ec64f8c950ad2155c2fc8307146a0a8c311819e814f1ffc006c00d194100863ff80010042328c24484f70012319c64a84d900da116c41291b10b3a322c0d2842901f6116425e84fe8043328c010800d06663282010cc9f0002020c001899d0f5e1d5c225800d0012008428c8ca108d20ddc6338ad718ea227c0534021800200840048083000631b426c87748043000404183870005003600080830006003428a80130042116c3ff8519027e03c401087ff08c2327a078cc9d01e2328a010c00d004203263f58000804300342d68021062603343ff80c881e70e141bd40cd8002004c28a800901063fdc2348ed303a203ec07982d8819300040068021082a0c5418985190b5a004c28a827706ee00247428ca5022e033430986250aba16ac08082d9210e0d342c58a1d019229c208bc0050a32145476e833b14e204042b59087069a162c90b40cd800a000428c851509ca0b6406780110b5612c4080852314e2421c1a680c9a42e15aa010c0010b5a003400983770a2a040c004896b003b185c30c861b09ca045a009c00123760ddc23b85150a32004a006c11b0a260004006845d0ffe1184521811b03a6341c08180090106000c63a8ad7192a319c6458c9b194a022c26a880300761f3c3e98d270f4a328c21f82b51f423dc42968017004a266a006c7ff193e0004066811b1a0e0084330806d0ffe116c5218ff902a2047c0418003019200340a9801d0d4a362c64341539b161a52064c0210ffe0322066c5130235008608d85130236054408f85970ffe0024066842b090a054c63c8c6b194e0084656415380020334081811b02a215a414b811e819b000408d8151023e1ffc004808318ca32640668c9682a300049358026823f1ffc651411b823608e2065c0010012032a08dc0010012046c036845d24d61ffc2258083000631d464f8c671946326c2fa84d90b2e047a08dc7ff192a07743ff811b08c2120c0a884d91916000404180030ffe31d477e81530496101464241538002020c001803b085610c421f852d0b32092c0108e03158e316a0a8c7ff0012319a0a4c00100120c0c769411b80121ffc63380010ffe13dc0a080830006136408d8ca300b21f1464f41418002040c00482b51f4202cc0348894827f1ffc65240cd89aa0334001412f814a02ca08bc5ab05b103ee0008d7d0a4e03d652482d881973b4c16a80b300d2075205ac2870389029618990e4807300dc0e7401d9c5201f465440138002040c93582b5016621f42b3861f0b4e09ca004c01d002600243ff8ca080130004052801d0026393c0418003007214646d5918b0e5e2ef40048e5706ee02d40e48e62816b1eb44ce8e6d1c7a025622d8e1e8073000405580a502060ddc00e8013177a105c72780091cae02d404180031cba00e42308e851c3e025473187ff1cda3724650401380020ddc05280090106000c00980cb01ea2e9c72587ff19360a247c78737152e07243fd85bb1ca103d60658013014a03ec3ff80f481f7000406581170106000c0098377014a00240bc918b0e5e1eb44ce80fb175a072472c40fb8002020c00180370856120c267877c81eb00041bb80090106000c56b8c9d099e1dd40e48ca281970004009842b0012007404180030072032c72a8e4d0906133c2cc874720e21cbc033918b01e9032e0008377014a02ac05a810301960ad412084171ee1032e23080cb1c3201f40ee40cb80021184009842b0012020c00180cb1c42386c2cb8a9920e21cbc033918b08ca322a065c46100260294004807d0ffe032c64e859720e210140334013802603ec230845d1c2201f408dc7ff192903ee71d845b1c3a01f43ff8c9e80270024097811b002603ec71b84cf1c7103ee0008009025e046c009846b0b2e17d41bb8083000601b422d91b101f60a8c22c812d0aaa133c2f089011c3104be0008377014a49ac5cb81c880270ddc2e98012823738fc22d87ff0195004e0008009015602d40818083000604b4009806d1c6e2e5c19487ff1b16325408d837a825b38e422d8e1b00fa08e2009c0011da60a8c2cb85f50912004c71b845b01f6386422c84290b81004e00084891da60a8c2cb85f5022e020c001811f08ca004c1bd411f80023b4c15180af034a21c4244901120861d1c2aa84bd0e5e11648c58c94822f00040528519001200741bb80391b4a369c2678599022e))) (q (q (ReplayFast.packedGroup 6 0xc34687351d7a1cbc1428177006e004c6e982f11a9a00846ec828b1baa09e4828869d094641846e28c8908d20d24027826d0df5008600488471fc637742898dd4803b00240098d471dde02740ad82831bb235fc6e08dd30b321aac00e85fb1bba144c2a38dd51a9a41c493982671a1a478c6e2401d801200042cc80b51ef635340c78dd4802700246eb400d801201646a68dd509d23762004c001003a0ddc0068083000600dc004801308b611748d88b4f0056362c1518d5d00b60dea009c0130666000400e8083004211a200ec001004e0024006808f003a031c0cd802d1a8a1354009929710ea020c0018d931b5a118422d8da90eea367a013c01d018e00340478009004e066c6d2802d80020034004801d02ca031c0418003022a017a013c001005a009c00988750106000c28a85191c6e392c7298e51070e3932010c0130a32145409c801d018e41841148021098900b6013802b08b63862015c001002621d4041843900f611a47fb8661104a0b240158b1b03f206fc04540278666004a00ec0270a2a007401e802d1b4900f6000801310ea020c22e82c8805b0004004801d004e14546a284d5001a13b40098083000600dc1998469078608a2015c001002621d400480a6804f00041bb801310ea00241488027014e29845a74027800200140098333052200741bb808308d24184114833b0042411c28c8b3f0f1a3412010c0050002004c2a7906100120a447ea81a1020604646c5851b12d6103c10f82ac803b00040028103002621d4006808f0012020c0f0829106663f540d0801d014e11a42b482290b1e146c37586b90e161c3c3f2819f09d6255c4b1896112ce257c1e885750bae1a1c42d401d800a000400982911faa0ccc04181e1020621d428982451a0e06ec371868b012611a409c90610a9e21bc1148f23208e04c45fd82fb005e47dc1dc85831795004e013802b003a004c004800d00c63572009c001004e00ac00e802d06ee040c064800d00c62e1c4b581231a3e0004013802b003a00f426c800d0012059400991b1104a0a8c0d285990171004e000802700560074009800d00c600f400481650106000c01b928100421cbc0328e168043009c015801d001a018c01e80670912165c0108e1080cf00042cb800d0012059426c91b101c62092016c01d004e003401580630a2a00b470d403d8a2a052c006402d800200b4015837702060324013800d00c600745c3896b0106000c01b8009007a2c341418181012e1cbc1138065801210ac24190ef1ab900f6000802b06ee040c0648027001a018c00e8b8712d60c4c066402d80020074013800d0056018c0648377020600b45c3896b05ee0004131804f062a10541a7866f0b16292c1348a86805b146401e82f7005900f600080c906ee040c5c3896a805b013c20a825f0f1e0d3c7678849068221e200ec001005603241bb810308c214640168a81003a25ac7628313082a0d5492f401d800200ac009851500120072016c0010056146422d84610a2a009c006808f0012020c00180a3005a00f403380651c9a0abc72940678002009c015851508c2116c01e800d011e14640098083000638ec07b8e4080cb000426785970106000c44287ed0f9e3c24730403d8002002404180031c7235a472a8e0f1c9500b6000802b0a32116c23080130a2a003404780830006397c72c80f71ccd00ae00080270012020c001802d08c2116c0158d45007a36a46cf87ed09aa369201ec02b005a01946d6402b805a019422d802b1c7e000400680270106000c0328461006e019c0af80910e5e397c2cc8a9d1cb2144c01e8e6680cf00246b7406588b611840a880b6805700b400080270b2e174c0418003001a116c09c8461006e00240338b971c7635942fa815f00560a2409688c700ca341c0e98513011206ac14682fb0a5a0d5411540678002020c001800d08c200dc00480671ad6297c95a40678002020c001800d08c200dc0af80910e5e1eb4693899d09aa3932016c00d004e01f470c80010012003406b80270106000c01b80cb1a8a1354016842b00ce02cc15a80eb1b35019e00080cb16660ddc04a800901e2366c0338099014903c600080cb0106000c0138009001a035c6a284d5005a10ac01b80eb890a1df2016c001001235146c8802d236220942cb80e38546069405c40cb8002002400680d7004e032c708926b2362209415181a51aba388426a85970171032e0008083000600348c5872f012a009c00483771aba13546938e21056a019c289812e812b00340138009012a035c70c8e23000200340418003006e4a0400487351d7a364c4018d5c812b01f4006402d800236449358d9a805700040418003001a00dc5734027805a025400080cb005a003404180031c3e38f472b84610a2a009c72e8dab1cc626743d787310055032e00080e3005a020c00184f71c3e38f42308e5d016e398c4ce87af019636ac28c83871cc9032e00681a90f72393a05bc0130281019e0008103056a004c93580b3048243d40a08149019616242f9402d9c9e0004006807b011e0024041800300ce00b408180eb231602dc39a819f1ada2ef407c8ebd2106128c078813106523fe4011801707763f52078c0eb00120034033808f016e362c0cf40eb80ce36aa05bc00101e2043c033802d00120034276807b0106000c8c5872f0e6a) (ReplayFast.packedGroup 6 0x246e8406180c2000201ac005006901ae059800080bf02bc000405d9da60002029c00918dd01060368000807300246ed40258012374a006c4610072146401c8515001a40bc28b809d1196007400486c303fe0092006c00908c6000c0068c7c807311842318003001a006c63a400d801a1184009400d801200c42258037001e35fc01c8ddb0a9e003201cc00500121454007852d0a3201cc6ee8dd90bf61f32006c009000226743d988070a2a00346ec81b922ea32fa018c00904cd003e23080010012003c231800308b601ac029838d0026017436383a30c161134028833d04de0d0c77880890062216428a8519026637740808a4f208e0a6c8de82de8063002400284630026003c22d806b00a60e3402e86c700a23bc413783430c1600e401885191bba040419d8a4f0b9a411a01cc0090026003c22d806b00a60e3402e86c708c60144137844d011e1454020851300424984029838d00ba00e4026c00918f900e63638343071a230401c819f0742013433e803c80630014000800908c6004c007845b00d6014c1c6805d0d8e0e8c7b6805104de0d0c226860b006212bc28d805f0e260cec8c784b9044641642a8405f8dd21a4402f405d80ba2a4403e406b80024a8c2b4806b1da5019e000800900cd023e0008f451a0e1252045c34d0c4d020e0008005030901f60008009045e437410582de80cf247c7de82de80c70004004829880bf000416c91ad116d0146000806b047e3b4a018c31900bd00b60048c7f1b8205ec637402780120c4418e8424803b001400083f104c202ca00bc32706420762007c001000a00240078017013a40bc230801d0a2e07fc8dd8519105a219409480259382377200ec01708c2006e930801c802f00040048017004e406400d80e702b6118c0128eb106da22ac1418147015e015486e824f18fa03740014025800200240078017004e146c058845b08c2006c231802d0e12291c0338031031a103403f826f004900c60008009120e02c480c846108c6086420e8033061a00c48c7402d8002003c00b80270a360144058901908b61184231805f005a196c36c870718261a6418780311b9500b6000800508c6005c02884610162017c22d9019095e006c007802d06761b140c6807f0ace01f48c7402d80020024231801700a21184058805f001e009c28d801b2032039c10d87130b66463c34c807f05b206340a382a1237a02ba013c001000a002400b84610036406407384af001e064c0ff91bb0a321afc0948a81005a21441508842802f0014000801b001e009c0ff91bb0a3207cc2308129015e005c224888b005a013403d402788c2118c0958003004e0e3422d86d915063cd4015c0130012022a013c01b0012068c231812b0006014c5ee845b0a52024400940258ace019200dc38d0012009428c800f08c6000c251801b004e01442f184610d32197c32d844d0d8e00aa013c46100020024012851908c604ac00d85a10b4e003c001845b0162159c01386d9011e00e400940278a3204ac25180030126009c3858062804f0194004805d045621641418083020e009a049c00904b6024642c81068037000416c8497004a3e7c8fd8519001e118c23080b108b6111406880ab09c6006c25785e3017e18ac1b780091de20cf48fb403186de000200dc0010012034405580b1092e47ec251800302562a0c36e9241096a372c2b386150c9e190438485ef21f20d3c127801b00aa46f41418031011f096c045c859011302244f089e50ae22772044c0c3022100c60958003011200c401389c3138a15ec4e3408981ba020c1f28c748107270c4e285b11391006e0008005001202bc0a6814f043a0f241ba81730036481c6ff4025804a0e3203fc0010b4e03d2033c61f0b52372a012c001001e009430f85a905b2215c34989f908c2116c2b34025801e009428d405f8012019a012c0050002002402f802d009a003c23191bb08c202c422d8a83055a111444581291b960a940338005000200248dd81a1016234dc189802505420bcc3a483c6804b0004004822d004a02bc0fc81011bb9017e00080050012003c2318051095a12bc28d84610ce6116c058805f09ca0c242d3856700fa3eb417482e305ce0394074407d80121134032c6c70025017e0048001021a47f483e404d800a076a016c00500120004007836d0b42125c8fe85c91126146c0868214801f11840008009001e0e3428982250a2a118c445802d013a02340268edf205e3bb40588d07149e12b493c80e700be169c0328067861a1482032c009150a0ec4226806680bf0014004902f011a452412985150a263b7c93c84f706ca27041c28872805b000400280090a26003c1c6888b044a1454231802d00a212b425780b100be038407388ab149e0194226826f061a0d0c7d6836500f7270401e4065a29a000428a800f033e341c058851300ca019e000834f00ce3eb4357832880cf197c32e86c713822f9a032c3b50455017e289888b0a2a178c02f80638b02004a02fc0090002341c058860b089a3bc419e8fad013e0b6428280ae805b144c1c6805308b600b202dc0091afd00f60048ddc805b222c28a808d1506028c0cd8013005a3cd401cc95f12c615c44ae402d800a037c06d82ec80572b845e78b4d007201fa013cdb91cd632ac3768e748043002400e8c7d1b8235fc00280090002)) (q (ReplayFast.packedGroup 6 0xdac22c85eb006e146409480e703f200f4011813b10921b0c4e04037802a001c078804101ba03d41b584590bd6483403a802b02060ddc01080ab023e04d40a784e1029a051c28d866d05f2351c01b837f23ee007a01bc3770e261ac41bd807306e1008600380f50056001c06e804102a6041403a8dc3003610e40109261003e391c23a402180ea0082015c02b01ba141407a402b81e2037402085e70a121162011c025003602643aa8092803f01d400d84390966058c095811b12910056003801f0202082c18880dd032a0dac020811901e2052c031815f00ea006c21c80f5019e19e400a80231e02188426385150055008e0278067045e0bec039401f82020c4406e819506d6010408c80f10296018c081801b0872351c025817f007e03d40708071019e036425d80158a46154a005c00b0311001e00f8015016a0124766828322920dec939800703ca01b4049816f0071007e00a809d002a02d40248ecd24e6064403a805300aa007c0118069006e0dfc099813901dd00de03a80b5002a064493980491d9a00dc0298055003e008c0bd851b016245241bb828f0076016490c80db01de11ec180916a80b301a4011837702ae0ca40888fbf01c6283200fc05f0232007a01dc055002a00dc05a819100a6146c0248ecd1dd6056c8a4837b24e6001c00d803b00ea1b6c02c805f003f370c8d9801f01dd016600d8377004601a40ab81d9022201ac29680f7099a079402c8cfc80ab02b400a8053003610e476e80b524e63f7c05285950ede128c0248ecd05063bac0ad914906f6064401d83f3010204cc5048153022214b422087a90f4e1e4c75e8055072a496c27a87e880ab005401b801b094600ec05a80491d9a06448a48133141210e43b7927300a602040a981110a5a11043d5872d1dba3f7c0528eeb03e201ac2f380b106ee0ca419580550f021f9c76a851b0dd615b40b985d306f601e41bc85ff101220743b586d504a208ec4da40ad816a0054775801b08721f9c8a48edd1daa49cc0b980f280b31aac0654053802a02d48a4927302e60dec0c88513007a1b0c04880311382421c1c240318a06142c07b806a802b0134003c0b5002a07840298025002a006c03a8439015e000404984690062005428c8515003a0ddc057800706f6016405880df02aa081c4f78ec5059d016600a8519007a05b4003837b00721b2c02c4007800e006a02cc5150a32007417a4031802a006c01d842900da009405780cb0906133c000809302da1df2003c16b000d0056036803100b2009400d801500da02dc1bd81831e9a3c5c85d872f0e661cd429687291d7a0e4402d8113015a00f428980b9234e0b8444240b780da016c00d918b02f21ccc85d87290a5a3a9c127841280b3009402d8059003600ec214918b02f21cbc399873505823c5c85d87ad0f7a1ca475e84a5094e3a9c1c88337022602dc241818b110a469c1ea924d0a3e16bc34084190476284410487bb0f121b3438a91d50e2d02de00d918b0e661ca41c88ea702f242ec78b84a30172093c8c587351d7a1cdc3c9810f0a5a05e4065921705d60bec1bd82890d560e5c1a88117097e024a05ac031013102b60bc918b0e6a3af42ea872f0f5a016421a8811249a113c28e865880a702e428a805a806f01d43df801a806300940188037006201b4063801b1e1a3ff4029808d016d00c628a80b9015a015c2678515003612a401d843d0f4200c459540ad80360256786804c806f006c83487a71d7a414c02d40318036031c214816502d2034406a809d0906133c8a080948037003405a400f8246061a006c00d001e0132006c461001a078400d400f806200342318461001e14b42a780370e6e1cbc39a87fb1d7a004c01280cb02f214c401e851323ce02e201bc003006e462495a80cc8143008c05e81528013028469640018002002408640058012000400280ac832b00241248000831f001434b418984fa00020c3c00905be0002038c00500020024038413b827600020c2c0091fad06064c4800082ff0aec000417d800a0912005c00500150046002801082f7132c000417783da00020bac009114d05ce002825282cf001410a4109801204220b2c0090499058e004885882c30014353415f80124a740004159800200241554157846600020aacd370001054e319800082a300241f14137800a04da040c009010100ce0048032829700247d74149801228a20a0c00914b104fe00284b6827b00244ff41398012281a099c907000104c6002839a825f00141cc412d8012176a094d1d10001048e1b68000823f0adc000411b8012322208ccbd70001045e4298000822b341c000411184d20002083d0f90001040e330800082030024813800081f73c1400040f99fee000207bc00506c103d6002922081e346c400040eb801249e2073d09b00010396002835a81c7001419d40e1800a0ce206fd1bb000103764128000816302c400040db9f3e000206bcfbb000103560048d4e80d301a400040d18012352a066c0091bc1032e0048dd8819300246c140c38012378a05cc0091ba902de0048d80816b00246e240b380122d72057c00916b1029e0048d0e814b001418440a3800a035204fc0091a2102660048d0c812f002415e409580123542049c0091a9902460048422811f002421240898012377a03ec005043901ce00482a080db) (q (ReplayFast.packedGroup 6 0x17c022802b06ee003428980190076001409f8035002a090c0078b730ece019c0428055007225bc0594031803e4524018804c807b012408c803e80630fcc00f800900620bec02783770042078400380490056018408c8025002e00f401fc075005100f6027851302f2012402f8119010e078401d8afd01de128c33b801a802f012402f800d0ede20e42898016806300341fe80f905f61ae44f6818d01020f1200fc007004207840248027003e001401b401f8042028400f801b1e2e0132016c6b70ca1000e05880470092017c0158377078201f4001803901ee1c4a014c0490232061c0a580530005009e2898009801200f2010c01100b50076026800b813a00da004c01d00160a0c00485d1010d0076004800b0506021c8d5801d00de061a00ec00b010e00442a686eb0a8a0c4433a80310012009c4e04009801600241418eef00990026003801b0052004402d869d0dd605e406981790092017c0d287651d7a4aa468084f5094612a400e810f03d20544049883900110076024805f008e0ddc001804b00a202bc07d80928017002c008c0010035002e02b86eb00420044031803f0016007407186c10c7a160a00ec03f011a1bac00580070dd601744e0401180ae1bac008851b00ee067c003806b009200ac022805f005a030400e8049023200ac1bb8073012e052c0be83250006495c07e402d8092017c020801d805a01ca008c02100ae007401f80070dd6002c375805d0092017c015811506ee00444e0802d008a0194030810680231bac02e801113810176022802300b90046024805f0dd6141403480110149019630686170d7901060248045006a090c0c3401d80ca1bac0368041003901b603286eb003a01ae06b815d00e1019600684b30dd601941e083bd0a3613dc06b800902ba25544ac8967154a1bd44b140658dd6146c02080d702ba259c4ac86f112c90086010803e80c70a7c01b403f8dd6146a010c6eb00ae00c401f834701220edc07580d70cca0084046815c80431bac02b80eb004200fc1a280d7026604f40a0800d00d9017633d834d0696000a02bc05d00ae260202ec6eb00630074005c0310015015e4bd86ef0de61bdc4bf897d0a9225da020c5150081014e12185930ea1012e023805880870114001400580ba017c021809b1d9a001403c8123028e054a01fc133011d00860998020800300fc000804c807f014c01b4001807e014c01280011ada012c296816d217500065de8057000201347868d3080a7001c28c8515003a012c0248023003204a40318065009a011c02485150252008c28c801d0032018c015811902964a8c02f8ecf0026000c02981ef13ce25ba032c04900be04640158043013e026a025c025009600fc0328d31006e0252032c06500de04a2032c04b000e012402f81a5013a013404c85150eaa36dc6b440638b4201fc6e5404b815e013c28a800100961464032806300d60bec0c9888f053646f408c868480d7145428c806500c601bc08c805d00d6052c04180fd000e000a037c007009101962d08eb123320a6c58f81668097032c01fc04b007e004a025c5ad004a14cc037804b0b5a0192025c037009a0ddc0438ea10f2a012c585815480df14cc2d68037009a00941bb806f010e3a84024804b025205541a4816d164501be02785330b5a00dc02680871d4201240158053023201ba034c5c5014901960318007009200ac023804b01ca04a408c818702960c94001812f00a6127c06286210149012e023806900b100de01b803f800e008a01bc0071a8e012c04580490056017c08c8037000a061c0a58089011900de777804b0092017c03c81190032351c04580370a2607649398143006a01f409f821700063fc41a68064806f3bbc025804900be01e4015800d006e49846a380910d8600fc0ce8061020e19ec32e807a8143003408d409f829607bc001408b800e351c02481f300bd022612180a300050186030805980b2000a043c2831dde013414480ca810b012403080828103063c0c0407981fe04c4107800280eb02ac058832880e30034259811b12b501be0a5800280db013c07680e91496192c054406b86220c3c04b402b80920172001c02b000501a6093800280cf04740014061824a000a02cc26500050156042800280a7048400140438086000a022c0450005011e023800280930184001404182ee068a01fc06f017500ee05f80a08017002c0b040398cb6022a01bc7e1025900b628a817480570184043402388ce000a010c343011d007e0a4810902e2029a00ac02d06f6060c4694007802a001c06e81a500820464081801b0872008400f80b1024600ac28d812901ce07dc0118e470835007e00380dd003e14240ca40218a26007c00a8519000e11740818377036a048c2d080210c9a00da00fc00702b2013c00f4037800e005422e810306ee06d409185a1233200842a68718803f001c06e81a50046007a00ac00708ba005405880070082046407880dd00ea006c21c8377005600dc23d85e708b21da4085839320ae131c0eb8039009e0bdc57d80ef03e605147b68dc321da20540c2403980ea001c06e81a5004604ac01c4023800e010409480228073001c06e804108b2042c015905702c6006c21c811b13b2275c4ea856f013e02240648efb018500de003801501ba069407881030082006c21c837701ea) (ReplayFast.packedGroup 4 0x56002c000803f00220024003801d008e004c057800f002a01641a280050052003403881a3028e050c001801e802b00ac0008007002200f2002c06f007e000401580070022003c02380af0026014c01c803703320cfc0148017003e001c0138001001600140048011041a004c01780af003205ec42a821700e600b401880150b661c4a00bc02b00de00fc00380110002007402380af00a600dc19f8055001e4a7c11740138082004c000802b000e00140088009008e02fc03080350076183430b865b002e1b140198712802702ac000c00700460002007c005010d0006002801301960014043801d0036000429988c1069100160378009000e144c28c8005009a0094021801b004205e48f28f13001d010e0d2803e808301bc08c403f80de017a015c007005500f61bb803c80730ddc01c403b86ee04da01bc3770c4d00d61bb812e801b0034123403186ee1ac2017c00d0965003e00781ea803f003c4bb401586ee18aa007c02103c2007c0048031000e008c00780370042078400f8009000e011402480af002a00d4289803a802b00bc00f8007008a0054021803f042203a201fc01f000e00bc00a802b048600840f080310092017c0228377033e016407d4015808a019c042400f8092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31083 : (runProg 6 (evenMask 217) (s31083,get4 s31083 0) p31083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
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
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h44 h72 h82 h85 h102 h103 h104 h108 h110 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u100 := (R (R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104) u120 120)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u36 := (R u100 Z1818 100)
  have good : Claims4 f s31083 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3820,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u112 Z822 112),(R Z5098 u120 120),(R u112 Z822 112),(R u112 Z822 112)⟩,⟨Z1635,(R (R Z6757 u44 44) u108 108),Z1635,Z1635⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7716 u44 44) u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u100 Z182 100),Z4050,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z5813 u120 120),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R Z6979 u24 24),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u91 Z546 91),(R Z4498 u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u82 Z1353 82),Z6190,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R Z2406 u48 48),Z7191,(R Z2406 u48 48),(R Z2406 u48 48)⟩,Z3291⟩,⟨⟨Z690,(R (R Z4812 u8 8) u72 72),Z690,Z690⟩,⟨Z1511,Z6534,Z1511,Z1511⟩,⟨Z2665,(R Z7429 u24 24),Z2665,Z2665⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3862,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z924 82),Z5159,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1655,(R (R Z6841 u44 44) u108 108),Z1655,Z1655⟩,⟨(R u121 Z2940 121),(R (R Z7752 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z300,Z4156,Z300,Z300⟩,⟨(R Z1145 u85 85),Z5946,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2112,(R (R Z7019 u44 44) u108 108),Z2112,Z2112⟩,Z3166⟩,⟨⟨Z602,Z4616,Z602,Z602⟩,⟨(R u91 Z1389 91),(R (R Z6265 u44 44) u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2516 121),(R Z7251 u110 110),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3339⟩,⟨⟨(R Z722 u110 110),(R (R Z4856 u8 8) u72 72),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1530,Z6596,Z1530,Z1530⟩,⟨(R u101 Z2729 101),Z7457,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3980 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z971 91),Z5322,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1737 u38 38),Z6880,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2975 121),(R (R Z7781 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4242,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1198 u85 85),Z6026,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2207,Z7077,Z2207,Z2207⟩,(R Z3207 u110 110)⟩,⟨⟨(R Z643 u5 5),Z4730,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1424 91),(R Z6325 u110 110),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2578,Z7292,Z2578,Z2578⟩,Z3386⟩,⟨⟨Z758,(R (R Z4903 u8 8) u72 72),Z758,Z758⟩,⟨Z1546,(R (R Z6646 u44 44) u108 108),Z1546,Z1546⟩,⟨(R Z2779 u38 38),(R (R (R Z7636 u24 24) u44 44) u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4016 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u82 Z1027 82),(R Z5503 u120 120),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6921,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7829 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z498,Z4360,Z498,Z498⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6088,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2320 101),(R (R (R Z7152 u44 44) u108 108) u110 110),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3258⟩,⟨⟨Z674,(R (R (R Z4764 u8 8) u72 72) u120 120),Z674,Z674⟩,⟨(R Z1494 u85 85),Z6497,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2632,Z7358,Z2632,Z2632⟩,Z3469⟩,⟨⟨Z777,(R Z5047 u120 120),Z777,Z777⟩,⟨(R u91 Z1584 91),Z6697,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2829,(R (R Z7675 u24 24) u110 110),Z2829,Z2829⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3828,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z5103,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1643,(R (R Z6772 u44 44) u108 108),Z1643,Z1643⟩,⟨(R u57 Z2927 57),(R Z7721 u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4116,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1105 21),(R Z5857 u120 120),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1972 37),Z6992,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z555 91),Z4512,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1371 27),(R (R Z6207 u44 44) u108 108),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u112 Z2415 112),Z7198,(R u112 Z2415 112),(R u112 Z2415 112)⟩,(R u112 Z3300 112)⟩,⟨⟨Z700,(R (R Z4833 u8 8) u72 72),Z700,Z700⟩,⟨Z1515,Z6556,Z1515,Z1515⟩,⟨(R u100 Z2683 100),(R Z7438 u110 110),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z930 82),Z5163,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6854,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2944 121),(R Z7758 u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4178,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 Z1164 21),Z5969,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2135,(R Z7026 u110 110),Z2135,Z2135⟩,Z3175⟩,⟨⟨Z612,(R Z4680 u120 120),Z612,Z612⟩,⟨(R u91 Z1393 91),Z6280,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2529 121),Z7264,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3353⟩,⟨⟨Z728,(R (R Z4873 u8 8) u72 72),Z728,Z728⟩,⟨Z1534,(R (R Z6633 u44 44) u108 108),Z1534,Z1534⟩,⟨(R u101 Z2740 101),(R (R Z7470 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3988 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z980 91),(R Z5408 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1763 u102 102),Z6901,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2979 121),Z7793,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z471,Z4292,Z471,Z471⟩,⟨Z1232,Z6044,Z1232,Z1232⟩,⟨(R Z2220 u108 108),(R (R (R Z7111 u24 24) u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3211⟩,⟨⟨Z654,(R (R Z4742 u8 8) u72 72),Z654,Z654⟩,⟨(R u91 Z1428 91),Z6334,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u82 Z2583 82),Z7303,(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3408⟩,⟨⟨Z763,Z4919,Z763,Z763⟩,⟨Z1550,(R (R Z6651 u44 44) u108 108),Z1550,Z1550⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7648 u24 24),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4028 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1032,Z5596,Z1032,Z1032⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z6926 u110 110),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R Z3075 u44 44),(R Z7833 u110 110),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z506,(R Z4408 u120 120),Z506,Z506⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6096,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2336,(R (R Z7156 u44 44) u108 108),Z2336,Z2336⟩,Z3263⟩,⟨⟨Z678,(R (R Z4784 u8 8) u72 72),Z678,Z678⟩,⟨(R Z1499 u85 85),(R (R Z6508 u44 44) u108 108),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2645,(R (R Z7378 u44 44) u108 108),Z2645,Z2645⟩,Z3509⟩,⟨⟨(R Z800 u48 48),Z5076,(R Z800 u48 48),(R Z800 u48 48)⟩,⟨(R u91 Z1591 91),Z6712,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2847,Z7693,Z2847,Z2847⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3837,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z911 82),Z5116,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1647,Z6789,Z1647,Z1647⟩,⟨(R u121 Z2932 121),(R (R Z7734 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4132,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u82 Z1134 82),(R Z5869 u120 120),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u57 Z2070 57),Z6998,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z3142 121)⟩,⟨⟨Z567,(R Z4538 u120 120),Z567,Z567⟩,⟨(R u91 Z1380 91),Z6219,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2434 u103 103),(R Z7234 u24 24),(R Z2434 u103 103),(R Z2434 u103 103)⟩,(R u112 Z3309 112)⟩,⟨⟨Z708,(R (R Z4838 u8 8) u72 72),Z708,Z708⟩,⟨Z1520,(R (R Z6573 u44 44) u108 108),Z1520,Z1520⟩,⟨(R u100 Z2693 100),Z7444,(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z934 82),Z5181,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6866 u44 44) u108 108),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u57 Z2949 57),Z7766,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4186,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1182,(R (R Z6001 u44 44) u108 108),Z1182,Z1182⟩,⟨(R (R Z2164 u108 108) u110 110),Z7036,(R (R Z2164 u108 108) u110 110),(R (R Z2164 u108 108) u110 110)⟩,Z3188⟩,⟨⟨(R Z616 u108 108),Z4700,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1399 27),Z6308,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2547,(R (R Z7275 u44 44) u108 108),Z2547,Z2547⟩,Z3373⟩,⟨⟨Z739,(R (R Z4891 u8 8) u72 72),Z739,Z739⟩,⟨Z1538,(R (R Z6638 u44 44) u108 108),Z1538,Z1538⟩,⟨Z2764,(R Z7475 u110 110),Z2764,Z2764⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3996 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1011 u18 18) u24 24),Z5432,(R (R Z1011 u18 18) u24 24),(R (R Z1011 u18 18) u24 24)⟩,⟨(R Z1788 u36 36),Z6907,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2998,(R (R (R Z7821 u44 44) u108 108) u110 110),Z2998,Z2998⟩⟩,⟨⟨Z481,Z4308,Z481,Z481⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z6073 u44 44) u108 108),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u37 Z2281 37),Z7124,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3233⟩,⟨⟨Z665,(R (R Z4752 u8 8) u72 72),Z665,Z665⟩,⟨Z1447,Z6344,Z1447,Z1447⟩,⟨(R u82 Z2587 82),(R Z7340 u24 24),(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3432⟩,⟨⟨Z768,Z4970,Z768,Z768⟩,⟨(R u27 Z1554 27),(R Z6665 u110 110),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R (R Z7653 u24 24) u44 44) u108 108),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4035 u8 8) u72 72) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1044 21),(R Z5721 u120 120),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1883 37),Z6935,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z3096,(R Z7840 u110 110),Z3096,Z3096⟩⟩,⟨⟨Z510,Z4420,Z510,Z510⟩,⟨(R Z1331 u18 18),(R (R Z6141 u44 44) u108 108),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R (R Z2353 u38 38) u48 48),Z7167,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,Z3268⟩,⟨⟨Z682,(R (R (R Z4795 u8 8) u72 72) u120 120),Z682,Z682⟩,⟨Z1503,Z6517,Z1503,Z1503⟩,⟨Z2649,(R (R Z7382 u44 44) u108 108),Z2649,Z2649⟩,Z3517⟩,⟨⟨Z806,Z5085,Z806,Z806⟩,⟨(R u91 Z1598 91),Z6730,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2856 u103 103) u120 120),(R Z7699 u110 110),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z918 82),(R Z5134 u120 120),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1651,Z6830,Z1651,Z1651⟩,⟨(R u121 Z2936 121),(R (R (R Z7748 u44 44) u108 108) u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z294 u72 72),Z4140,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u82 Z1138 82),Z5910,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u121 Z2100 121),Z7005,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z588 u44 44),Z4548,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1384 91),Z6236,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u112 (R u104 Z2481 104) 112),Z7244,(R u112 (R u104 Z2481 104) 112),(R u112 (R u104 Z2481 104) 112)⟩,Z3321⟩,⟨⟨Z718,(R (R Z4846 u8 8) u72 72),Z718,Z718⟩,⟨Z1526,(R Z6577 u110 110),Z1526,Z1526⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7450,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3895 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z941 27),(R Z5187 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1712,(R Z6871 u110 110),Z1712,Z1712⟩,⟨(R u57 Z2954 57),(R (R Z7777 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z411 1),Z4206,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1194,(R Z6006 u110 110),Z1194,Z1194⟩,⟨(R Z2168 u110 110),(R Z7070 u24 24),(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3199⟩,⟨⟨Z628,(R Z4718 u120 120),Z628,Z628⟩,⟨(R u27 Z1403 27),(R (R Z6321 u44 44) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2568,(R Z7282 u110 110),Z2568,Z2568⟩,Z3380⟩,⟨⟨Z752,(R (R (R Z4899 u8 8) u72 72) u120 120),Z752,Z752⟩,⟨Z1542,(R (R Z6642 u44 44) u108 108),Z1542,Z1542⟩,⟨(R Z2774 u38 38),Z7483,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4004 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u82 Z1019 82),(R Z5460 u120 120),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R Z1817 u103 103),Z6913,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7825 u44 44) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z491,Z4328,Z491,Z491⟩,⟨Z1254,(R Z6080 u110 110),Z1254,Z1254⟩,⟨(R u37 Z2291 37),Z7136,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3245⟩,⟨⟨Z670,(R (R Z4757 u8 8) u72 72),Z670,Z670⟩,⟨(R u21 Z1467 21),(R (R (R Z6468 u24 24) u44 44) u108 108),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2606,Z7349,Z2606,Z2606⟩,Z3446⟩,⟨⟨Z773,(R Z5025 u120 120),Z773,Z773⟩,⟨(R u27 Z1570 27),Z6691,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2813,(R (R (R Z7670 u24 24) u44 44) u108 108),Z2813,Z2813⟩,Z3749⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4042 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5750,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1899 101),Z6942,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z3102 u108 108),Z7850,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4456 u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u82 Z1348 82),(R Z6145 u110 110),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2395,Z7178,Z2395,Z2395⟩,Z3275⟩,⟨⟨Z686,(R (R Z4808 u8 8) u72 72),Z686,Z686⟩,⟨Z1507,Z6524,Z1507,Z1507⟩,⟨Z2656,Z7388,Z2656,Z2656⟩,Z3525⟩,⟨⟨(R u112 Z813 112),Z5090,(R u112 Z813 112),(R u112 Z813 112)⟩,⟨(R Z1628 u24 24),Z6743,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2864,(R (R (R Z7712 u44 44) u108 108) u110 110),Z2864,Z2864⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3821,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z824 u72 72),Z5099,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1640,(R Z6758 u110 110),Z1640,Z1640⟩,⟨(R u57 Z2915 57),(R (R Z7717 u44 44) u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u100 Z183 100),Z4052,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1095,Z5816,Z1095,Z1095⟩,⟨(R u37 Z1969 37),Z6982,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z548 91),(R Z4500 u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1356,Z6197,Z1356,Z1356⟩,⟨(R u112 Z2411 112),Z7192,(R u112 Z2411 112),(R u112 Z2411 112)⟩,(R u112 Z3293 112)⟩,⟨⟨Z691,(R (R Z4823 u8 8) u72 72),Z691,Z691⟩,⟨Z1512,Z6536,Z1512,Z1512⟩,⟨(R u100 Z2676 100),(R Z7430 u24 24),(R u100 Z2676 100),(R u100 Z2676 100)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z925 82),Z5160,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1656,Z6844,Z1656,Z1656⟩,⟨(R u121 Z2941 121),(R (R Z7753 u44 44) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4172,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1148,Z5954,Z1148,Z1148⟩,⟨Z2117,(R (R Z7020 u44 44) u108 108),Z2117,Z2117⟩,Z3172⟩,⟨⟨Z603,Z4620,Z603,Z603⟩,⟨(R u91 Z1390 91),(R (R Z6268 u44 44) u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2519 121),Z7254,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3341⟩,⟨⟨(R Z723 u110 110),(R (R Z4857 u8 8) u72 72),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1531,Z6600,Z1531,Z1531⟩,⟨(R u101 Z2732 101),Z7460,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3982 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z973 91),Z5403,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u100 Z1752 100),Z6882,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2976 121),(R Z7785 u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4246,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1200 u85 85),Z6028,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2214,Z7078,Z2214,Z2214⟩,(R Z3208 u110 110)⟩,⟨⟨Z645,Z4732,Z645,Z645⟩,⟨(R u91 Z1425 91),(R Z6326 u110 110),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2579,Z7296,Z2579,Z2579⟩,Z3388⟩,⟨⟨Z759,Z4915,Z759,Z759⟩,⟨Z1547,(R (R Z6647 u44 44) u108 108),Z1547,Z1547⟩,⟨Z2784,(R Z7640 u24 24),Z2784,Z2784⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4018 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u82 Z1028 82),(R Z5505 u120 120),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6922,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z3052,(R (R Z7830 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z499,Z4364,Z499,Z499⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6090,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2322 101),(R (R Z7153 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3259⟩,⟨⟨Z675,(R (R Z4765 u8 8) u72 72),Z675,Z675⟩,⟨(R Z1495 u85 85),Z6500,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2641,Z7359,Z2641,Z2641⟩,Z3470⟩,⟨⟨Z783,Z5048,Z783,Z783⟩,⟨(R u91 Z1585 91),Z6698,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2830,(R Z7678 u24 24),Z2830,Z2830⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3829,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u82 (R u65 Z859 65) 82),Z5106,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1644,(R Z6773 u110 110),Z1644,Z1644⟩,⟨(R u57 Z2929 57),Z7723,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4122,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1115,Z5860,Z1115,Z1115⟩,⟨(R u37 Z1973 37),(R (R Z6994 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z557 91),Z4520,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1377 27),(R (R Z6208 u44 44) u108 108),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u112 Z2418 112),Z7201,(R u112 Z2418 112),(R u112 Z2418 112)⟩,(R u112 Z3302 112)⟩,⟨⟨Z702,(R (R (R Z4834 u8 8) u72 72) u120 120),Z702,Z702⟩,⟨Z1516,Z6564,Z1516,Z1516⟩,⟨(R u100 Z2687 100),Z7440,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 Z931 82),Z5178,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z6863 u44 44) u108 108) u110 110),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2945 121),Z7763,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z326 u5 5),Z4180,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1167,(R Z5981 u24 24),Z1167,Z1167⟩,⟨(R Z2140 u44 44),Z7031,(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3178⟩,⟨⟨(R Z613 u108 108),Z4684,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1394,Z6285,Z1394,Z1394⟩,⟨Z2537,(R (R (R Z7272 u44 44) u108 108) u110 110),Z2537,Z2537⟩,Z3355⟩,⟨⟨Z729,(R (R Z4874 u8 8) u72 72),Z729,Z729⟩,⟨Z1535,(R (R Z6634 u44 44) u108 108),Z1535,Z1535⟩,⟨(R Z2748 u85 85),(R (R Z7471 u44 44) u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3641⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z3990 u8 8) u72 72),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u91 Z982 91),Z5409,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1765,Z6902,Z1765,Z1765⟩,⟨(R u121 Z2980 121),(R (R (R Z7818 u44 44) u108 108) u110 110),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z475,Z4296,Z475,Z475⟩,⟨Z1238,Z6060,Z1238,Z1238⟩,⟨(R Z2221 u108 108),(R Z7113 u24 24),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3219⟩,⟨⟨Z656,(R (R (R Z4747 u8 8) u72 72) u120 120),Z656,Z656⟩,⟨(R u91 Z1429 91),Z6335,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2584,(R Z7334 u24 24),Z2584,Z2584⟩,Z3412⟩,⟨⟨Z764,Z4946,Z764,Z764⟩,⟨Z1551,(R (R Z6652 u44 44) u108 108),Z1551,Z1551⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z7649 u24 24),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4030 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1033,Z5606,Z1033,Z1033⟩,⟨(R u37 Z1879 37),Z6928,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z3076 u44 44),(R Z7837 u110 110),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z507,Z4412,Z507,Z507⟩,⟨Z1307,Z6098,Z1307,Z1307⟩,⟨Z2348,(R (R Z7157 u44 44) u108 108),Z2348,Z2348⟩,Z3264⟩,⟨⟨Z679,(R (R Z4787 u8 8) u72 72),Z679,Z679⟩,⟨Z1500,(R Z6509 u110 110),Z1500,Z1500⟩,⟨Z2646,(R (R Z7379 u44 44) u108 108),Z2646,Z2646⟩,Z3510⟩,⟨⟨(R (R Z801 u8 8) u48 48),Z5082,(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨(R u91 Z1592 91),Z6713,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2850,Z7694,Z2850,Z2850⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3840,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z913 82),Z5127,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1648,Z6790,Z1648,Z1648⟩,⟨(R u121 Z2933 121),Z7737,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4134,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1135,(R Z5870 u120 120),Z1135,Z1135⟩,⟨(R u57 Z2074 57),Z7000,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u121 Z3143 121)⟩,⟨⟨Z570,(R Z4540 u120 120),Z570,Z570⟩,⟨(R u91 Z1381 91),Z6220,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u112 (R u104 Z2469 104) 112),Z7238,(R u112 (R u104 Z2469 104) 112),(R u112 (R u104 Z2469 104) 112)⟩,(R Z3312 u120 120)⟩,⟨⟨Z709,(R (R Z4843 u8 8) u72 72),Z709,Z709⟩,⟨Z1521,(R (R Z6574 u44 44) u108 108),Z1521,Z1521⟩,⟨(R Z2695 u120 120),(R (R Z7446 u44 44) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3883,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u82 Z935 82),Z5182,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6867 u44 44) u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2950 57),Z7767,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4188,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1183,(R (R Z6002 u44 44) u108 108),Z1183,Z1183⟩,⟨(R (R Z2165 u108 108) u110 110),(R (R Z7046 u44 44) u108 108),(R (R Z2165 u108 108) u110 110),(R (R Z2165 u108 108) u110 110)⟩,Z3193⟩,⟨⟨(R Z617 u108 108),Z4708,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1400 27),Z6312,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2553,(R (R Z7276 u44 44) u108 108),Z2553,Z2553⟩,Z3375⟩,⟨⟨Z744,(R (R (R Z4894 u8 8) u72 72) u120 120),Z744,Z744⟩,⟨Z1539,(R (R Z6639 u44 44) u108 108),Z1539,Z1539⟩,⟨Z2766,(R Z7476 u110 110),Z2766,Z2766⟩,Z3649⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z3998 u8 8) u72 72),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1014 u24 24),Z5441,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1789 u36 36),Z6908,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7822 u44 44) u108 108) u110 110),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z484,Z4312,Z484,Z484⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z6074 u44 44) u108 108),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u37 Z2284 37),(R (R Z7130 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3234⟩,⟨⟨Z666,(R (R Z4754 u8 8) u72 72),Z666,Z666⟩,⟨(R u21 Z1455 21),(R (R (R Z6465 u24 24) u44 44) u108 108),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2588,Z7343,Z2588,Z2588⟩,Z3436⟩,⟨⟨Z770,Z4988,Z770,Z770⟩,⟨(R u27 Z1558 27),(R Z6672 u110 110),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2806,(R (R (R (R Z7667 u24 24) u44 44) u108 108) u110 110),Z2806,Z2806⟩,Z3745⟩⟩,⟨⟨⟨Z139,(R (R (R Z4036 u8 8) u72 72) u120 120),Z139,Z139⟩,⟨(R u21 Z1046 21),Z5723,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 Z1885 37),Z6936,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z3099 u108 108),(R Z7842 u110 110),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z511,Z4428,Z511,Z511⟩,⟨(R u82 Z1344 82),(R (R Z6142 u44 44) u108 108),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R Z2354 u38 38),Z7169,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3269⟩,⟨⟨Z683,(R (R Z4796 u8 8) u72 72),Z683,Z683⟩,⟨Z1504,Z6518,Z1504,Z1504⟩,⟨Z2651,(R Z7384 u110 110),Z2651,Z2651⟩,Z3519⟩,⟨⟨(R u112 Z807 112),Z5086,(R u112 Z807 112),(R u112 Z807 112)⟩,⟨Z1606,Z6737,Z1606,Z1606⟩,⟨(R (R Z2857 u103 103) u120 120),Z7700,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z920 82),Z5135,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1652,(R (R Z6832 u44 44) u108 108),Z1652,Z1652⟩,⟨(R u121 Z2937 121),(R (R Z7749 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4142,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u82 Z1139 82),Z5918,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u121 Z2102 121),(R (R (R Z7016 u44 44) u108 108) u110 110),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3155⟩,⟨⟨Z592,Z4552,Z592,Z592⟩,⟨(R u91 Z1385 91),Z6249,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u112 (R (R Z2484 u108 108) u110 110) 112),Z7246,(R u112 (R (R Z2484 u108 108) u110 110) 112),(R u112 (R (R Z2484 u108 108) u110 110) 112)⟩,Z3322⟩,⟨⟨(R Z719 u110 110),(R (R Z4847 u8 8) u72 72),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1527,(R Z6580 u110 110),Z1527,Z1527⟩,⟨(R u37 Z2714 37),Z7451,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3974 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z945 27),(R Z5188 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6872 u110 110),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u57 Z2955 57),(R (R Z7778 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z429,Z4210,Z429,Z429⟩,⟨(R Z1195 u85 85),(R Z6008 u110 110),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2169 u108 108) u110 110),Z7071,(R (R Z2169 u108 108) u110 110),(R (R Z2169 u108 108) u110 110)⟩,Z3202⟩,⟨⟨(R Z639 u5 5),(R Z4720 u120 120),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1421 91),(R (R Z6322 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2573,Z7283,Z2573,Z2573⟩,Z3382⟩,⟨⟨Z753,(R (R (R Z4900 u8 8) u72 72) u120 120),Z753,Z753⟩,⟨Z1543,(R (R Z6643 u44 44) u108 108),Z1543,Z1543⟩,⟨(R Z2776 u38 38),Z7484,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4006 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1021,Z5462,Z1021,Z1021⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6916,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7826 u44 44) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z495,Z4348,Z495,Z495⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6082,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2313 101),(R (R Z7138 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3246⟩,⟨⟨Z671,(R (R Z4759 u8 8) u72 72),Z671,Z671⟩,⟨Z1470,(R (R Z6469 u24 24) u110 110),Z1470,Z1470⟩,⟨Z2616,Z7351,Z2616,Z2616⟩,Z3447⟩,⟨⟨Z774,Z5042,Z774,Z774⟩,⟨(R u27 Z1571 27),Z6694,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2815,(R (R (R Z7671 u24 24) u44 44) u108 108),Z2815,Z2815⟩,Z3750⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4044 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z5803 u120 120),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1901 101),(R Z6972 u24 24),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z3103 u108 108),Z7851,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u27 Z531 27),Z4460,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u82 Z1350 82),Z6154,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2398,(R (R Z7181 u44 44) u108 108),Z2398,Z2398⟩,Z3277⟩,⟨⟨Z687,(R (R (R Z4809 u8 8) u72 72) u120 120),Z687,Z687⟩,⟨Z1508,Z6525,Z1508,Z1508⟩,⟨Z2658,Z7391,Z2658,Z2658⟩,Z3563⟩,⟨⟨Z815,Z5091,Z815,Z815⟩,⟨Z1629,Z6744,Z1629,Z1629⟩,⟨Z2870,(R (R Z7713 u44 44) u108 108),Z2870,Z2870⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z830,Z5100,Z830,Z830⟩,⟨Z1641,Z6760,Z1641,Z1641⟩,⟨(R u57 Z2918 57),(R Z7719 u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u100 Z187 100),(R Z4106 u120 120),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u21 Z1103 21),(R Z5853 u120 120),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1970 37),(R (R Z6985 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u91 Z550 91),Z4504,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1362 27),(R (R Z6205 u44 44) u108 108),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u112 Z2412 112),(R (R Z7195 u44 44) u108 108),(R u112 Z2412 112),(R u112 Z2412 112)⟩,Z3294⟩,⟨⟨Z698,(R (R Z4826 u8 8) u72 72),Z698,Z698⟩,⟨Z1513,(R (R Z6542 u44 44) u108 108),Z1513,Z1513⟩,⟨Z2677,(R Z7431 u24 24),Z2677,Z2677⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z926 82),(R Z5161 u120 120),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1657,Z6847,Z1657,Z1657⟩,⟨(R u121 Z2942 121),(R Z7755 u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4174 u120 120),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1160 21),Z5961,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2122,(R (R Z7021 u44 44) u108 108),Z2122,Z2122⟩,Z3173⟩,⟨⟨Z605,Z4642,Z605,Z605⟩,⟨(R u91 Z1391 91),(R Z6269 u110 110),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2523 121),(R (R Z7258 u44 44) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3351⟩,⟨⟨Z724,(R (R Z4858 u8 8) u72 72),Z724,Z724⟩,⟨Z1532,(R (R (R Z6630 u44 44) u108 108) u110 110),Z1532,Z1532⟩,⟨(R u101 Z2734 101),(R (R (R Z7468 u44 44) u108 108) u110 110),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3984 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z977 91),(R Z5404 u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u100 Z1753 100),(R (R Z6894 u44 44) u108 108),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2977 121),Z7789,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z455,Z4272,Z455,Z455⟩,⟨Z1228,Z6038,Z1228,Z1228⟩,⟨(R Z2217 u108 108),Z7079,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R Z3209 u110 110)⟩,⟨⟨Z647,(R (R Z4733 u8 8) u72 72),Z647,Z647⟩,⟨(R u91 Z1426 91),(R Z6328 u110 110),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u82 Z2580 82),(R (R Z7300 u44 44) u108 108),(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3390⟩,⟨⟨Z760,(R Z4917 u120 120),Z760,Z760⟩,⟨Z1548,(R (R Z6648 u44 44) u108 108),Z1548,Z1548⟩,⟨Z2788,(R (R (R Z7645 u24 24) u44 44) u108 108),Z2788,Z2788⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4020 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1029 82),Z5557,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u100 Z1860 100),Z6923,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z3073 u44 44),(R (R Z7831 u44 44) u108 108),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z501,Z4368,Z501,Z501⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6092,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2325 u110 110),(R (R Z7154 u44 44) u108 108),(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3260⟩,⟨⟨Z676,(R (R Z4766 u8 8) u72 72),Z676,Z676⟩,⟨Z1496,(R (R Z6505 u44 44) u108 108),Z1496,Z1496⟩,⟨Z2642,(R (R Z7363 u44 44) u108 108),Z2642,Z2642⟩,Z3472⟩,⟨⟨Z789,(R Z5051 u120 120),Z789,Z789⟩,⟨(R u91 Z1586 91),Z6699,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2832,(R (R Z7690 u44 44) u108 108),Z2832,Z2832⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3830,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 (R u65 Z866 65) 82),Z5113,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1645,Z6782,Z1645,Z1645⟩,⟨(R u121 Z2930 121),Z7727,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4126,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u82 Z1132 82),(R Z5863 u120 120),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u37 Z1974 37),(R Z6995 u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z3137 121)⟩,⟨⟨Z560,Z4532,Z560,Z560⟩,⟨(R u91 Z1378 91),(R Z6209 u110 110),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2421,(R (R (R Z7231 u24 24) u44 44) u108 108),Z2421,Z2421⟩,Z3303⟩,⟨⟨Z703,(R (R Z4836 u8 8) u72 72),Z703,Z703⟩,⟨Z1517,Z6566,Z1517,Z1517⟩,⟨Z2688,Z7441,Z2688,Z2688⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z932 82),(R Z5179 u120 120),(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6864 u44 44) u108 108),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u57 Z2947 57),Z7764,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z343,Z4182,Z343,Z343⟩,⟨Z1180,Z5985,Z1180,Z1180⟩,⟨Z2152,Z7033,Z2152,Z2152⟩,Z3180⟩,⟨⟨(R Z614 u108 108),Z4688,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1395 27),Z6305,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2541,(R (R Z7273 u44 44) u108 108),Z2541,Z2541⟩,Z3359⟩,⟨⟨Z732,(R (R Z4889 u8 8) u72 72),Z732,Z732⟩,⟨Z1536,(R (R Z6636 u44 44) u108 108),Z1536,Z1536⟩,⟨Z2753,(R (R Z7472 u44 44) u108 108),Z2753,Z2753⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3992 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z985,(R Z5412 u120 120),Z985,Z985⟩,⟨(R Z1786 u36 36),(R Z6905 u24 24),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u121 Z2981 121),(R (R (R Z7819 u44 44) u108 108) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z478,(R Z4300 u120 120),Z478,Z478⟩,⟨(R Z1248 u72 72),Z6062,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2276,(R (R Z7121 u44 44) u108 108),Z2276,Z2276⟩,Z3231⟩,⟨⟨Z657,(R (R Z4749 u8 8) u72 72),Z657,Z657⟩,⟨(R u91 Z1430 91),Z6336,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u82 Z2585 82),(R (R (R Z7336 u24 24) u44 44) u108 108),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3415⟩,⟨⟨Z765,Z4947,Z765,Z765⟩,⟨Z1552,(R Z6657 u110 110),Z1552,Z1552⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z7650 u24 24),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4032 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1034,Z5661,Z1034,Z1034⟩,⟨(R u37 Z1880 37),Z6931,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z3091,(R Z7838 u110 110),Z3091,Z3091⟩⟩,⟨⟨Z508,Z4414,Z508,Z508⟩,⟨(R Z1329 u18 18),Z6100,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R (R Z2350 u38 38) u48 48),(R Z7159 u110 110),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,Z3265⟩,⟨⟨Z680,(R (R Z4793 u8 8) u72 72),Z680,Z680⟩,⟨Z1501,(R Z6510 u110 110),Z1501,Z1501⟩,⟨Z2647,(R (R Z7380 u44 44) u108 108),Z2647,Z2647⟩,Z3512⟩,⟨⟨(R (R Z803 u8 8) u48 48),Z5083,(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨(R u91 Z1596 91),Z6720,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7696,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3841,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u82 Z914 82),Z5129,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1649,Z6792,Z1649,Z1649⟩,⟨(R u121 Z2934 121),Z7738,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4136,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1136,(R Z5871 u120 120),Z1136,Z1136⟩,⟨(R u121 Z2093 121),(R (R Z7002 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3144 121)⟩,⟨⟨Z576,Z4544,Z576,Z576⟩,⟨(R u91 Z1382 91),Z6221,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u112 (R u104 Z2470 104) 112),(R (R Z7241 u44 44) u108 108),(R u112 (R u104 Z2470 104) 112),(R u112 (R u104 Z2470 104) 112)⟩,Z3317⟩,⟨⟨Z711,(R (R Z4844 u8 8) u72 72),Z711,Z711⟩,⟨Z1524,(R (R Z6575 u44 44) u108 108),Z1524,Z1524⟩,⟨Z2700,(R Z7447 u110 110),Z2700,Z2700⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3884,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,(R Z5183 u120 120),Z936,Z936⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6868 u44 44) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2951 57),Z7768,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z352 u103 103),Z4194,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1184,(R (R Z6004 u44 44) u108 108),Z1184,Z1184⟩,⟨(R (R Z2166 u108 108) u110 110),Z7048,(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,Z3195⟩,⟨⟨Z618,(R Z4712 u120 120),Z618,Z618⟩,⟨(R u27 Z1401 27),Z6313,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2558,(R (R Z7277 u44 44) u108 108),Z2558,Z2558⟩,Z3376⟩,⟨⟨Z747,(R (R Z4895 u8 8) u72 72),Z747,Z747⟩,⟨Z1540,(R (R Z6640 u44 44) u108 108),Z1540,Z1540⟩,⟨Z2768,(R Z7478 u110 110),Z2768,Z2768⟩,Z3651⟩⟩,⟨⟨⟨Z88,(R (R Z4000 u8 8) u72 72),Z88,Z88⟩,⟨(R u82 Z1016 82),Z5443,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u100 Z1799 100),(R (R Z6910 u44 44) u108 108),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7823 u44 44) u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z486,Z4316,Z486,Z486⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z6075 u44 44) u108 108),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u37 Z2285 37),Z7132,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3237⟩,⟨⟨Z668,(R (R Z4755 u8 8) u72 72),Z668,Z668⟩,⟨(R u21 Z1456 21),(R (R (R Z6466 u24 24) u44 44) u108 108),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2594,(R (R Z7346 u44 44) u108 108),Z2594,Z2594⟩,Z3441⟩,⟨⟨Z771,Z5023,Z771,Z771⟩,⟨(R u27 Z1560 27),Z6676,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2807,(R (R (R Z7668 u24 24) u44 44) u108 108),Z2807,Z2807⟩,Z3746⟩⟩,⟨⟨⟨Z141,(R (R Z4038 u8 8) u72 72),Z141,Z141⟩,⟨(R u21 Z1047 21),Z5724,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6939 u44 44) u108 108),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z3100,Z7843,Z3100,Z3100⟩⟩,⟨⟨(R u27 Z515 27),Z4448,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1345,(R (R Z6143 u44 44) u108 108),Z1345,Z1345⟩,⟨(R (R Z2355 u38 38) u48 48),(R Z7176 u24 24),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,Z3271⟩,⟨⟨Z684,(R (R Z4801 u8 8) u72 72),Z684,Z684⟩,⟨Z1505,Z6519,Z1505,Z1505⟩,⟨Z2652,(R Z7385 u110 110),Z2652,Z2652⟩,Z3521⟩,⟨⟨Z809,Z5088,Z809,Z809⟩,⟨Z1622,(R (R Z6741 u44 44) u108 108),Z1622,Z1622⟩,⟨Z2860,Z7701,Z2860,Z2860⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z921 82),Z5136,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1653,(R Z6833 u110 110),Z1653,Z1653⟩,⟨(R u121 Z2938 121),(R (R Z7750 u44 44) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4144,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u82 Z1140 82),(R Z5930 u110 110),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u121 Z2106 121),(R (R Z7017 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3158⟩,⟨⟨Z593,(R Z4608 u120 120),Z593,Z593⟩,⟨(R u91 Z1387 91),Z6255,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u57 Z2490 57),Z7248,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3326⟩,⟨⟨(R Z720 u110 110),(R (R Z4848 u8 8) u72 72),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1528,Z6584,Z1528,Z1528⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7452,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3976 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u27 Z954 27),Z5190,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6873 u110 110),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u121 Z2973 121),(R (R Z7779 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4238 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1196 u85 85),Z6014,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2170,(R (R Z7075 u44 44) u108 108),Z2170,Z2170⟩,(R Z3205 u110 110)⟩,⟨⟨(R Z640 u5 5),Z4724,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1422 91),(R (R Z6323 u44 44) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u82 Z2574 82),Z7288,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3384⟩,⟨⟨Z754,(R (R Z4901 u8 8) u72 72),Z754,Z754⟩,⟨Z1544,(R (R Z6644 u44 44) u108 108),Z1544,Z1544⟩,⟨(R Z2777 u38 38),Z7485,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4008 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1022,(R Z5499 u120 120),Z1022,Z1022⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6917,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7827 u44 44) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z496,Z4352,Z496,Z496⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6084,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2316 101),Z7140,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3251⟩,⟨⟨Z672,(R (R Z4762 u8 8) u72 72),Z672,Z672⟩,⟨Z1476,(R Z6480 u24 24),Z1476,Z1476⟩,⟨Z2626,(R (R Z7355 u44 44) u108 108),Z2626,Z2626⟩,Z3449⟩,⟨⟨Z775,(R Z5043 u120 120),Z775,Z775⟩,⟨(R u27 Z1572 27),Z6695,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2821,(R (R (R Z7672 u24 24) u44 44) u108 108),Z2821,Z2821⟩,Z3752⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4046 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z5807 u120 120),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1902 101),(R (R (R Z6975 u24 24) u44 44) u108 108),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z3105,Z7852,Z3105,Z3105⟩⟩,⟨⟨(R u91 Z541 91),Z4464,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u82 Z1351 82),Z6156,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2401,(R Z7182 u110 110),Z2401,Z2401⟩,Z3279⟩,⟨⟨Z688,(R (R Z4810 u8 8) u72 72),Z688,Z688⟩,⟨Z1509,Z6526,Z1509,Z1509⟩,⟨Z2660,Z7393,Z2660,Z2660⟩,Z3564⟩,⟨⟨(R u112 Z816 112),Z5093,(R u112 Z816 112),(R u112 Z816 112)⟩,⟨(R Z1631 u24 24),Z6747,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2881 u24 24),(R (R Z7714 u44 44) u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3824,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z5101,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1642,Z6763,Z1642,Z1642⟩,⟨(R u57 Z2923 57),(R Z7720 u110 110),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z188 u72 72),Z4114,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u21 Z1104 21),Z5854,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1971 37),(R Z6986 u110 110),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z554 91),Z4506,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1368 27),(R (R Z6206 u44 44) u108 108),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u112 Z2414 112),(R Z7196 u110 110),(R u112 Z2414 112),(R u112 Z2414 112)⟩,(R u112 Z3296 112)⟩,⟨⟨Z699,(R (R Z4827 u8 8) u72 72),Z699,Z699⟩,⟨Z1514,(R (R Z6544 u44 44) u108 108),Z1514,Z1514⟩,⟨(R u100 Z2681 100),(R (R Z7437 u44 44) u108 108),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z927 82),Z5162,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1658,(R (R Z6849 u44 44) u108 108),Z1658,Z1658⟩,⟨(R u121 Z2943 121),(R Z7756 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4176 u120 120),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1162 21),Z5965,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2134,(R Z7023 u110 110),Z2134,Z2134⟩,Z3174⟩,⟨⟨Z608,Z4676,Z608,Z608⟩,⟨(R u91 Z1392 91),Z6274,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 Z2525 121),Z7261,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3352⟩,⟨⟨Z726,(R (R (R Z4872 u8 8) u72 72) u120 120),Z726,Z726⟩,⟨Z1533,(R (R (R Z6632 u44 44) u108 108) u110 110),Z1533,Z1533⟩,⟨(R u101 Z2738 101),(R (R Z7469 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3637⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z3986 u8 8) u72 72),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u91 Z979 91),Z5405,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u100 Z1754 100),Z6900,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2978 121),Z7792,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z459,Z4280,Z459,Z459⟩,⟨Z1229,Z6040,Z1229,Z1229⟩,⟨(R Z2219 u108 108),(R Z7108 u24 24),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R Z3210 u110 110)⟩,⟨⟨Z648,(R (R Z4740 u8 8) u72 72),Z648,Z648⟩,⟨(R u91 Z1427 91),Z6333,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u82 Z2582 82),(R Z7301 u110 110),(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3407⟩,⟨⟨Z761,Z4918,Z761,Z761⟩,⟨Z1549,(R (R Z6649 u44 44) u108 108),Z1549,Z1549⟩,⟨Z2797,(R (R Z7646 u24 24) u110 110),Z2797,Z2797⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4026 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 Z1030 82),Z5587,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z6925 u44 44) u108 108),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z3074,(R (R Z7832 u44 44) u108 108),Z3074,Z3074⟩⟩,⟨⟨Z504,Z4404,Z504,Z504⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6094,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2335,(R (R Z7155 u44 44) u108 108),Z2335,Z2335⟩,Z3262⟩,⟨⟨Z677,(R (R Z4767 u8 8) u72 72),Z677,Z677⟩,⟨(R Z1498 u85 85),(R (R Z6507 u44 44) u108 108),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2644,(R (R (R Z7377 u44 44) u108 108) u110 110),Z2644,Z2644⟩,Z3508⟩,⟨⟨(R (R Z799 u8 8) u48 48),Z5073,(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R u91 Z1590 91),Z6700,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2845,(R Z7691 u110 110),Z2845,Z2845⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z910 82),Z5115,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1646,(R (R Z6786 u44 44) u108 108),Z1646,Z1646⟩,⟨(R u121 Z2931 121),Z7728,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z247,Z4128,Z247,Z247⟩,⟨(R u82 Z1133 82),(R Z5865 u120 120),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u57 Z2067 57),Z6997,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3138 121)⟩,⟨⟨Z565,Z4536,Z565,Z565⟩,⟨(R u91 Z1379 91),Z6217,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2427,(R (R Z7232 u24 24) u110 110),Z2427,Z2427⟩,(R u112 Z3306 112)⟩,⟨⟨Z705,(R (R Z4837 u8 8) u72 72),Z705,Z705⟩,⟨Z1518,Z6568,Z1518,Z1518⟩,⟨(R u100 Z2689 100),Z7442,(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z933 82),Z5180,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6865 u44 44) u108 108),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u57 Z2948 57),Z7765,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4184,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1181,Z5993,Z1181,Z1181⟩,⟨Z2163,Z7035,Z2163,Z2163⟩,Z3186⟩,⟨⟨(R Z615 u108 108),(R Z4696 u120 120),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1398 27),Z6307,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2544,(R (R Z7274 u44 44) u108 108),Z2544,Z2544⟩,Z3372⟩,⟨⟨Z733,(R (R (R Z4890 u8 8) u72 72) u120 120),Z733,Z733⟩,⟨Z1537,(R (R Z6637 u44 44) u108 108),Z1537,Z1537⟩,⟨Z2758,(R (R Z7473 u44 44) u108 108),Z2758,Z2758⟩,Z3644⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z3994 u8 8) u72 72),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z989,Z5431,Z989,Z989⟩,⟨(R Z1787 u36 36),Z6906,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2982 121),(R (R (R Z7820 u44 44) u108 108) u110 110),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z480,Z4304,Z480,Z480⟩,⟨(R Z1249 u120 120),Z6068,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u37 Z2278 37),(R Z7122 u110 110),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3232⟩,⟨⟨Z660,(R (R Z4751 u8 8) u72 72),Z660,Z660⟩,⟨Z1446,Z6341,Z1446,Z1446⟩,⟨(R u82 Z2586 82),(R Z7338 u24 24),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3417⟩,⟨⟨Z766,(R Z4948 u120 120),Z766,Z766⟩,⟨Z1553,(R Z6660 u110 110),Z1553,Z1553⟩,⟨(R Z2804 u102 102),(R Z7651 u24 24),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4034 u8 8) u72 72) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1040,Z5695,Z1040,Z1040⟩,⟨(R u37 Z1882 37),(R Z6934 u24 24),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z3093,(R Z7839 u110 110),Z3093,Z3093⟩⟩,⟨⟨Z509,Z4416,Z509,Z509⟩,⟨Z1330,Z6112,Z1330,Z1330⟩,⟨(R (R Z2351 u38 38) u48 48),(R Z7162 u110 110),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,Z3266⟩,⟨⟨Z681,(R (R Z4794 u8 8) u72 72),Z681,Z681⟩,⟨Z1502,(R Z6512 u110 110),Z1502,Z1502⟩,⟨Z2648,(R (R Z7381 u44 44) u108 108),Z2648,Z2648⟩,Z3515⟩,⟨⟨Z804,(R Z5084 u120 120),Z804,Z804⟩,⟨(R u91 Z1597 91),(R (R Z6724 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7698 u44 44) u108 108),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z916 82),Z5132,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1650,(R (R (R Z6822 u24 24) u44 44) u108 108),Z1650,Z1650⟩,⟨(R u121 Z2935 121),Z7739,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4138,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1137,Z5874,Z1137,Z1137⟩,⟨(R u121 Z2096 121),(R Z7003 u110 110),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3149 121)⟩,⟨⟨Z582,Z4546,Z582,Z582⟩,⟨(R u91 Z1383 91),Z6225,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u112 Z2471 112),(R Z7242 u110 110),(R u112 Z2471 112),(R u112 Z2471 112)⟩,Z3319⟩,⟨⟨Z714,(R (R (R Z4845 u8 8) u72 72) u120 120),Z714,Z714⟩,⟨Z1525,(R (R Z6576 u44 44) u108 108),Z1525,Z1525⟩,⟨(R u37 Z2703 37),Z7449,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z938 27),Z5184,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6870 u110 110),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u57 Z2952 57),(R (R (R Z7776 u44 44) u108 108) u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z406,Z4198,Z406,Z406⟩,⟨Z1193,(R Z6005 u110 110),Z1193,Z1193⟩,⟨(R Z2167 u108 108),(R (R Z7061 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,Z3197⟩,⟨⟨Z621,(R Z4716 u120 120),Z621,Z621⟩,⟨(R u27 Z1402 27),Z6316,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2563 u18 18),(R Z7279 u110 110),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3378⟩,⟨⟨Z751,(R (R (R Z4898 u8 8) u72 72) u120 120),Z751,Z751⟩,⟨Z1541,(R (R Z6641 u44 44) u108 108),Z1541,Z1541⟩,⟨Z2771,Z7479,Z2771,Z2771⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4002 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u82 Z1018 82),Z5452,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u100 Z1801 100),(R Z6911 u110 110),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7824 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z488,Z4324,Z488,Z488⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z6076 u44 44) u108 108),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u37 Z2290 37),Z7133,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3239⟩,⟨⟨Z669,(R (R Z4756 u8 8) u72 72),Z669,Z669⟩,⟨(R u21 Z1461 21),(R (R (R Z6467 u24 24) u44 44) u108 108),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2600,(R Z7347 u110 110),Z2600,Z2600⟩,Z3443⟩,⟨⟨Z772,Z5024,Z772,Z772⟩,⟨(R u27 Z1565 27),Z6689,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2811,(R (R (R Z7669 u24 24) u44 44) u108 108),Z2811,Z2811⟩,Z3747⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4040 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 Z1053 21),(R Z5747 u120 120),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1898 101),(R Z6940 u110 110),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z3101 u108 108),Z7844,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u27 Z518 27),Z4452,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u82 Z1347 82),(R (R Z6144 u44 44) u108 108),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2382,Z7177,Z2382,Z2382⟩,Z3273⟩,⟨⟨Z685,(R (R Z4802 u8 8) u72 72),Z685,Z685⟩,⟨Z1506,Z6520,Z1506,Z1506⟩,⟨Z2654,(R Z7387 u110 110),Z2654,Z2654⟩,Z3524⟩,⟨⟨(R u112 Z810 112),Z5089,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1625,(R Z6742 u110 110),Z1625,Z1625⟩,⟨Z2861,Z7703,Z2861,Z2861⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z922 82),Z5137,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1654,Z6835,Z1654,Z1654⟩,⟨(R u121 Z2939 121),(R (R Z7751 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4146,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1141,Z5938,Z1141,Z1141⟩,⟨(R u121 Z2109 121),(R (R Z7018 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3161⟩,⟨⟨Z596,Z4612,Z596,Z596⟩,⟨(R u91 Z1388 91),Z6257,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u57 Z2493 57),(R (R Z7250 u44 44) u108 108),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3327⟩,⟨⟨(R Z721 u110 110),(R (R (R Z4855 u8 8) u72 72) u120 120),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1529,Z6588,Z1529,Z1529⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7454 u44 44) u108 108),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3978 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z967 91),Z5192,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6878,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u121 Z2974 121),(R (R Z7780 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4240 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1197 u85 85),Z6016,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2193 u44 44),(R Z7076 u110 110),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3206⟩,⟨⟨(R Z642 u5 5),Z4728,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1423 91),(R (R Z6324 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u82 Z2577 82),Z7289,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3385⟩,⟨⟨Z755,(R (R Z4902 u8 8) u72 72),Z755,Z755⟩,⟨Z1545,(R (R Z6645 u44 44) u108 108),Z1545,Z1545⟩,⟨(R Z2778 u38 38),Z7487,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4014 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u82 Z1026 82),Z5500,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z6920 u24 24),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7828 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z497,(R Z4356 u120 120),Z497,Z497⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6086,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2317 101),Z7141,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3257⟩,⟨⟨Z673,(R (R Z4763 u8 8) u72 72),Z673,Z673⟩,⟨Z1483,(R Z6488 u24 24),Z1483,Z1483⟩,⟨Z2627,(R Z7356 u110 110),Z2627,Z2627⟩,Z3463⟩,⟨⟨Z776,Z5044,Z776,Z776⟩,⟨(R u91 Z1580 91),Z6696,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2827,(R (R Z7674 u24 24) u110 110),Z2827,Z2827⟩,Z3754⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z4048 u8 8) u72 72),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z5812 u120 120),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1903 101),(R (R Z6976 u24 24) u110 110),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z544 91),Z4468,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1352,Z6189,Z1352,Z1352⟩,⟨(R Z2404 u48 48),Z7187,(R Z2404 u48 48),(R Z2404 u48 48)⟩,Z3282⟩,⟨⟨Z689,(R (R Z4811 u8 8) u72 72),Z689,Z689⟩,⟨Z1510,Z6528,Z1510,Z1510⟩,⟨Z2662,(R (R (R Z7427 u24 24) u44 44) u108 108),Z2662,Z2662⟩,Z3566⟩,⟨⟨(R u112 Z819 112),Z5096,(R u112 Z819 112),(R u112 Z819 112)⟩,⟨Z1634,Z6749,Z1634,Z1634⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7715 u44 44) u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3818⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31083 ok31083)
