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
private def s42537 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889394241) (lf 8707854076080038838292) (lf 57349)) (node (lf 810740302977712260) (lf 1008893184392585246) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 11806208975238779568176) (lf 9150611967044938924060) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6913040483) (lf 990873289868673044) (lf 6913040483) (lf 6913040483))) (node (node (lf 1188972293469052932) (lf 3293467) (lf 130855037943876) (lf 1188972293469052932)) (node (lf 59927477723173) (lf 1035935129162006586) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695949) (lf 1080981569588084776) (lf 1695949) (lf 1695949)) (node (lf 16040943843) (lf 1112519962998456388) (lf 16040943843) (lf 16040943843))) (node (node (lf 86321931657363) (lf 3178833) (lf 8781650074967428808752) (lf 86321931657363)) (node (lf 101716973625493) (lf 954848892573876252) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443482325) (lf 8486511175887282241582) (lf 16443482325) (lf 16443482325)) (node (lf 2056419) (lf 8707745983091911983112) (lf 2056419) (lf 2056419))) (node (node (lf 981871590655615122) (lf 3416479) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1548349) (lf 1117019161089736806) (lf 1548349) (lf 1548349)) (node (lf 68725987057755) (lf 1117018065336205412) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889607277) (lf 8117414147233648443406) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 1335431) (lf 141304224686305) (lf 8117306067439661121562) (lf 1335431)) (node (lf 11745419399) (lf 1008913530189774888) (lf 11745419399) (lf 11745419399)) (node (lf 1153027620231151792) (lf 1144001175226777630) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852564549) (lf 12616958003) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379454317793767399556) (lf 3260715) (lf 140752253354076) (lf 7379454317793767399556)) (node (lf 131403519221903) (lf 116561655914580) (lf 131403519221903) (lf 131403519221903)) (node (lf 1941709) (lf 954858784151683116) (lf 1941709) (lf 1941709)) (node (lf 9298240007368016167116) (lf 8190993954647226564616) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 2080579607) (lf 3178845) (lf 8707854102468317904964) (lf 2080579607)) (node (lf 1564857) (lf 1026913083681701928) (lf 1564857) (lf 1564857)) (node (lf 9076798001593970114710) (lf 9150611980239078457396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 8781713103371979554824) (lf 7852564533) (lf 7852564533))) (node (node (lf 12684861589) (lf 107214867136570) (lf 12684861589) (lf 12684861589)) (node (lf 68723839311901) (lf 7895918118056491204636) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053717661) (lf 1144046260975550548) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224768189) (lf 1062927584633421838) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 13221568645) (lf 3293443) (lf 96768029491236) (lf 13221568645)) (node (lf 97318121824393) (lf 126456924258348) (lf 97318121824393) (lf 97318121824393)) (node (lf 11953940565910645915652) (lf 954855485616783400) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1099008066820014244) (lf 16577691740) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 113810124972175) (lf 3408183) (lf 8191237164420267802660) (lf 113810124972175)) (node (lf 1369129474381430824) (lf 1135023667417153620) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14966972559) (lf 1135009369000722476) (lf 14966972559) (lf 14966972559)) (node (lf 132507192058031) (lf 8707556831907562078216) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 31337759285257) (lf 3539303) (lf 1153042459476590672) (lf 31337759285257)) (node (lf 3825639465) (lf 864786795630952494) (lf 3825639465) (lf 3825639465)) (node (lf 16711852185) (lf 8486529196882861523002) (lf 16711852185) (lf 16711852185)) (node (lf 974935) (lf 8117261024846317568014) (lf 974935) (lf 974935))) (node (node (lf 122608365592731) (lf 963877532842246168) (lf 122608365592731) (lf 122608365592731)) (node (lf 864795044787683484) (lf 9371702679952213475356) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 105785658228184424664121374) (lf 9150621013826612281444) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872513900345000124) (lf 108861583835156) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9597689991) (lf 3293455) (lf 129754184122416) (lf 9597689991)) (node (lf 3959808035) (lf 1144021519413788718) (lf 3959808035) (lf 3959808035)) (node (lf 7896134315035445444742) (lf 900825489865179176) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6913040425) (lf 1112496871106445348) (lf 6913040425) (lf 6913040425))) (node (node (lf 10403094675) (lf 3178821) (lf 7231970450385677025328) (lf 10403094675)) (node (lf 8855301943827497287824) (lf 1035953271707844708) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14698569875) (lf 1144031961552699436) (lf 14698569875) (lf 14698569875)) (node (lf 132507124990128) (lf 7305649318299359805448) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 32437673631771) (lf 3342703) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622825) (lf 16107765904) (lf 16711622825) (lf 16711622825)) (node (lf 8255168603) (lf 1144046259633373248) (lf 8255168603) (lf 8255168603)) (node (lf 8389615707) (lf 7231862345302922264590) (lf 8389615707) (lf 8389615707))) (node (node (lf 55528357437477) (lf 963877533110681628) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341855) (lf 1117002669220626460) (lf 8523341855) (lf 8523341855)) (node (lf 9371954918370892693662) (lf 806234502379896840) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 140204578824383) (lf 7305703368091958116372) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 155655) (lf 141304359002361) (lf 103364428267546) (lf 155655)) (node (lf 1026919682161262724) (lf 131954482855966) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11806492703664705568816) (lf 1117024659453181980) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15369789603) (lf 10335182874) (lf 15369789603) (lf 15369789603))) (node (node (lf 84122371432581) (lf 3440927) (lf 122059079008326) (lf 84122371432581)) (node (lf 4228259887) (lf 1135014320964337722) (lf 4228259887) (lf 4228259887)) (node (lf 1695939) (lf 9298167911833444024360) (lf 1695939) (lf 1695939)) (node (lf 68726792429613) (lf 135804450734160) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 99516339658901) (lf 3293521) (lf 9445615774628938547260) (lf 99516339658901)) (node (lf 134702859460757) (lf 1144000076923781148) (lf 134702859460757) (lf 134702859460757)) (node (lf 16443416725) (lf 1080966177230372916) (lf 16443416725) (lf 16443416725)) (node (lf 1859763) (lf 8191246156226359771144) (lf 1859763) (lf 1859763))) (node (node (lf 1286173) (lf 3383707) (lf 1286173) (lf 1286173)) (node (lf 68723839311931) (lf 139654084034686) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555767837) (lf 1117019164847833190) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889492541) (lf 8191237152325639897102) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1597603) (lf 141303956250817) (lf 792718202181648410) (lf 1597603)) (node (lf 1384489) (lf 1116999921246863400) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 8264979101420431556638) (lf 565315) (lf 565315)) (node (lf 130307497681093) (lf 13154803780) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 112160656195716) (lf 3440943) (lf 130857722298476) (lf 112160656195716)) (node (lf 1071961176731410598) (lf 126457260564582) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449747535) (lf 1144009971319816236) (lf 7449747535) (lf 7449747535)) (node (lf 1135037413930598604) (lf 81372987424776) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10268893331) (lf 3293533) (lf 990900775847329862) (lf 10268893331)) (node (lf 1564851) (lf 1134999474738790440) (lf 1564851) (lf 1564851)) (node (lf 14430150809) (lf 1080969476167958586) (lf 14430150809) (lf 14430150809)) (node (lf 16712114389) (lf 6936642382528994508814) (lf 16712114389) (lf 16712114389))) (node (node (lf 990895282651873428) (lf 125357412974692) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 68723570745373) (lf 9371657643955939688476) (lf 68723570745373) (lf 68723570745373)) (node (lf 9298167940976811278492) (lf 1117024663345496150) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224719085) (lf 8781641049076476379150) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11006509092) (lf 11074183301)) (node (lf 101716705222793) (lf 138551552344108) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412634141899923931268) (lf 1116985074618040360) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 15838576691) (lf 7449927751) (lf 7449927751))) (node (node (lf 927837191354318991) (lf 3359035) (lf 8781541981979301953572) (lf 927837191354318991)) (node (lf 132503030849705) (lf 1035945575126450262) (lf 132503030849705) (lf 132503030849705)) (node (lf 22549241934) (lf 1135012667535654956) (lf 22549241934) (lf 22549241934)) (node (lf 131407411994799) (lf 103363220307976) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10330428896601853558792) (lf 3178861) (lf 8707863122861712195676) (lf 10330428896601853558792)) (node (lf 4362543129) (lf 1116988374764159022) (lf 4362543129) (lf 4362543129)) (node (lf 16711753881) (lf 1144046259230720058) (lf 16711753881) (lf 16711753881)) (node (lf 2023639) (lf 96766553096206) (lf 2023639) (lf 2023639))) (node (node (lf 999886538786652302) (lf 131954482806808) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1135011022429913244) (lf 864776894657429532) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 140202833862871) (lf 1117024664419237990) (lf 140202833862871) (lf 140202833862871)) (node (lf 2089087) (lf 129752305074196) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134610055) (lf 3227925) (lf 108864268189756) (lf 10134610055)) (node (lf 1342130966965370924) (lf 954870335466537012) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 13490512069) (lf 9150449844055423057960) (lf 13490512069) (lf 13490512069)) (node (lf 197918938923048) (lf 1112510065246175268) (lf 197918938923048) (lf 197918938923048))) (node (node (lf 7748434236364146507923) (lf 3293509) (lf 8191237171017337569328) (lf 7748434236364146507923)) (node (lf 1482931) (lf 1144039662764933220) (lf 1482931) (lf 1482931)) (node (lf 51132995510293) (lf 1144037459110920236) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007733) (lf 8707601867903835865096) (lf 1007733) (lf 1007733))) (node (node (lf 10404224882845128286226) (lf 3539315) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4094124059) (lf 1008922874427998292) (lf 4094124059) (lf 4094124059)) (node (lf 14967087323) (lf 1008922878186094676) (lf 14967087323) (lf 14967087323)) (node (lf 8255135803) (lf 8191093037137563779086) (lf 8255135803) (lf 8255135803))) (node (node (lf 88255274414894044227608610) (lf 1116999920441557020) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114341567) (lf 8486457122796149047324) (lf 17114341567) (lf 17114341567)) (node (lf 70925010329693) (lf 990890333439754248) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881521099733975230) (lf 7305757411287486660628) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 548883) (lf 141304358969585) (lf 120956614574106) (lf 548883)) (node (lf 6912548903) (lf 107213658357800) (lf 6912548903) (lf 6912548903)) (node (lf 141300197744817) (lf 9372080982320913285148) (lf 141300197744817) (lf 141300197744817)) (node (lf 8634112179769926238370) (lf 1112479278249050138) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 110511187435657) (lf 3195173) (lf 14764703824) (lf 110511187435657)) (node (lf 3154436111) (lf 963877535526600768) (lf 3154436111) (lf 3154436111)) (node (lf 1925315) (lf 9298194933431208296488) (lf 1925315) (lf 1925315)) (node (lf 13429788191944845590572) (lf 1112518865097424988) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 117110136348821) (lf 3424597) (lf 8781713131959281877052) (lf 117110136348821)) (node (lf 9002857885867424759956) (lf 1116979578671136798) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 9150449850652492824628) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 999873890375827464) (lf 8389599349) (lf 8389599349))) (node (node (lf 51131384569877) (lf 3539327) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064438813) (lf 9150395792063801491480) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839366271999406669852) (lf 139654084493438) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792889672658419804) (lf 891790796914212878) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2483101701) (lf 9482770506747171700928) (lf 882790194729222170) (lf 2483101701)) (node (lf 26940786647049) (lf 107214866432044) (lf 26940786647049) (lf 26940786647049)) (node (lf 1614019) (lf 1144024267119116318) (lf 1614019) (lf 1614019)) (node (lf 134706081079461) (lf 13289021510) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1171471) (lf 3309873) (lf 792723699739787300) (lf 1171471)) (node (lf 1450033) (lf 139651399532611) (lf 1450033) (lf 1450033)) (node (lf 5302181903) (lf 131953475354668) (lf 5302181903) (lf 5302181903)) (node (lf 69826438291503) (lf 8707529810309797806088) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671546515) (lf 3277151) (lf 1153030364848586822) (lf 10671546515)) (node (lf 1564823) (lf 13422952492) (lf 1564823) (lf 1564823)) (node (lf 16711868617) (lf 1008916280176803898) (lf 16711868617) (lf 16711868617)) (node (lf 16980549813) (lf 8117234003248553295886) (lf 16980549813) (lf 16980549813))) (node (node (lf 52228882915343) (lf 878287699444989976) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557187741) (lf 7084306414808068325404) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825498701911) (lf 9298194964217533874272) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224653501) (lf 84672327663636) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1006706695) (lf 3211529) (lf 130852890460196) (lf 1006706695)) (node (lf 828755251310133384) (lf 109964250431534) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12027736550504854511682) (lf 7084360464600666636328) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 127008828350631) (lf 15972810803) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 97316511015049) (lf 3195197) (lf 1071946878650286116) (lf 97316511015049)) (node (lf 106114751733905) (lf 1144031966183538774) (lf 106114751733905) (lf 106114751733905)) (node (lf 5839167571) (lf 126457259802668) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762365821102) (lf 120955406614536) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10268893333) (lf 3309933) (lf 10268893333) (lf 10268893333)) (node (lf 12953526453) (lf 109963646206010) (lf 12953526453) (lf 12953526453)) (node (lf 1117010369560772760) (lf 8412724209487914467392) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 13872528070710259515448) (lf 9530114062) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1335331) (lf 878288799225069596) (lf 1335331) (lf 1335331)) (node (lf 4362592303) (lf 1134992876326191132) (lf 4362592303) (lf 4362592303)) (node (lf 140202699612375) (lf 1144052859924365436) (lf 140202699612375) (lf 140202699612375)) (node (lf 115457138711704186634616894) (lf 7231862348601457147924) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13356032135) (lf 3408153) (lf 129754989428796) (lf 13356032135)) (node (lf 4094042157) (lf 131954483036212) (lf 4094042157) (lf 4094042157)) (node (lf 110514207752328) (lf 1026930677478359080) (lf 110514207752328) (lf 110514207752328)) (node (lf 7449976939) (lf 999895880608145456) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004497941) (lf 3227975) (lf 8707755012281399296048) (lf 29139004497941)) (node (lf 1482805) (lf 1144040762276560998) (lf 1482805) (lf 1482805)) (node (lf 12544308434414017740820) (lf 138554572242988) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023669) (lf 792708306576998408) (lf 2023669) (lf 2023669))) (node (node (lf 10404369013426501148690) (lf 3424633) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 94905178124558541550665754) (lf 1035951069262037088) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070931) (lf 1144031966519083094) (lf 14967070931) (lf 14967070931)) (node (lf 16980598971) (lf 7231916388498450808846) (lf 16980598971) (lf 16980598971))) (node (node (lf 88255274414894044227608580) (lf 107212987269150) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819226783) (lf 8412679153700431380508) (lf 12819226783) (lf 12819226783)) (node (lf 1585337444088922192) (lf 9530433550) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 70927023841401) (lf 891794095449096212) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1204357) (lf 141304358772929) (lf 140747824168986) (lf 1204357)) (node (lf 11342766215) (lf 878307491728326696) (lf 11342766215) (lf 11342766215)) (node (lf 141300197695665) (lf 963857187447603230) (lf 141300197695665) (lf 141300197695665)) (node (lf 59930162520101) (lf 11006828580) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 7379382255801213173892) (lf 3506473) (lf 17180917840) (lf 7379382255801213173892)) (node (lf 91277957943850287122137102) (lf 131954483134528) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15906480325) (lf 9298275998224501112872) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091621) (lf 6936615357632695353352) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7822230218758660702340) (lf 3408215) (lf 999906875724660804) (lf 7822230218758660702340)) (node (lf 466967) (lf 837761899331797032) (lf 466967) (lf 466967)) (node (lf 14430134471) (lf 1144024268595511348) (lf 14430134471) (lf 14430134471)) (node (lf 8389566565) (lf 8781641045777941495816) (lf 8389566565) (lf 8389566565))) (node (node (lf 121506572230805) (lf 9664225324) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738221977629) (lf 6198817663272125448220) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053766813) (lf 8412724220483030745172) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852565098911132447113276) (lf 8781541969884674048014) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630814725) (lf 9482761497348356702400) (lf 1062934181703188506) (lf 4630814725)) (node (lf 3825541129) (lf 116561319460908) (lf 3825541129) (lf 3825541129)) (node (lf 1613893) (lf 810740295393443880) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260004) (lf 1466448) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1216014783430770703) (lf 3424565) (lf 8117414159328276348964) (lf 1216014783430770703)) (node (lf 35737416605737) (lf 1026937276360065108) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966972615) (lf 109963645501484) (lf 14966972615) (lf 14966972615)) (node (lf 13503584176538181550126) (lf 6493947543058389352456) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14429642887) (lf 3408225) (lf 8781650087062056714310) (lf 14429642887)) (node (lf 2023575) (lf 126453501706284) (lf 2023575) (lf 2023575)) (node (lf 16711950549) (lf 1144024268998164538) (lf 16711950549) (lf 16711950549)) (node (lf 9298276040562678857908) (lf 6051225688587089690638) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 87421577519247) (lf 878304192119652376) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557138589) (lf 8264898035527627112476) (lf 106115557138589) (lf 106115557138589)) (node (lf 52232909938719) (lf 9298276029010826690656) (lf 52232909938719) (lf 52232909938719)) (node (lf 139104664395965) (lf 90169885884436) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1543626759) (lf 3162383) (lf 108863462883376) (lf 1543626759)) (node (lf 3959808045) (lf 1035935128356700206) (lf 3959808045) (lf 3959808045)) (node (lf 127007486189767) (lf 900822191330246696) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108012517094375590) (lf 17181335680) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1543675923) (lf 3408193) (lf 8781641061171104284708) (lf 1543675923)) (node (lf 864788446912512144) (lf 131956429316192) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14698586323) (lf 1008922871206674476) (lf 14698586323) (lf 14698586323)) (node (lf 132507192107185) (lf 140746616209416) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12416393365) (lf 3244399) (lf 12416393365) (lf 12416393365)) (node (lf 12953526441) (lf 131954281414720) (lf 12953526441) (lf 12953526441)) (node (lf 6376104027) (lf 9371954901322555981888) (lf 6376104027) (lf 6376104027)) (node (lf 1153058410315284664) (lf 130851414065166) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1017911383462019235) (lf 878304192388087836) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4228341791) (lf 954873082634993692) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161194702) (lf 9127223304) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358985951) (lf 8191093040436098662420) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 9740061028098481635332) (lf 3162395) (lf 13153992772) (lf 9740061028098481635332)) (node (lf 7315365933) (lf 878307492936286266) (lf 7315365933) (lf 7315365933)) (node (lf 745539) (lf 1135017068535447592) (lf 745539) (lf 745539)) (node (lf 876643) (lf 1112497972765573188) (lf 876643) (lf 876643))) (node (node (lf 83417800140907063963435012) (lf 3244363) (lf 1062946276331094064) (lf 83417800140907063963435012)) (node (lf 93091568025198314593337364) (lf 1135043458626453624) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916693) (lf 1144052852273938476) (lf 14295916693) (lf 14295916693)) (node (lf 2007219) (lf 8781496930589865377800) (lf 2007219) (lf 2007219))) (node (node (lf 120409073885339) (lf 3187075) (lf 120409073885339) (lf 120409073885339)) (node (lf 1126004373065261234) (lf 1035953268285292644) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16846119067) (lf 1135030264822464608) (lf 16846119067) (lf 16846119067)) (node (lf 16846250171) (lf 8191147080333092323342) (lf 16846250171) (lf 16846250171))) (node (node (lf 99517145063557) (lf 878307491057238046) (lf 99517145063557) (lf 99517145063557)) (node (lf 1581121) (lf 8486511165991677591580) (lf 1581121) (lf 1581121)) (node (lf 17248821471) (lf 1112497969544347668) (lf 17248821471) (lf 17248821471)) (node (lf 70927023808577) (lf 999880487445594132) (lf 70927023808577) (lf 70927023808577)))))) (node (node (node (node (node (lf 155653) (lf 70926620958785) (lf 9445723839029763080212) (lf 155653)) (node (lf 1026919682362613922) (lf 1008913529518686238) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 96718788228421268288241712) (lf 9298185919634883772444) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7181475939) (lf 1062947928283119636) (lf 7181475939) (lf 7181475939))) (node (node (lf 84122371432583) (lf 3326235) (lf 140750642741316) (lf 84122371432583)) (node (lf 11068532865974057410596) (lf 131953878130746) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1679555) (lf 8412724196293774934056) (lf 1679555) (lf 1679555)) (node (lf 16846282987) (lf 108863664291910) (lf 16846282987) (lf 16846282987))) (node (node (lf 99516071190675) (lf 3211601) (lf 7305793462074738245692) (lf 99516071190675)) (node (lf 134702591025301) (lf 1008892088102420508) (lf 134702591025301) (lf 134702591025301)) (node (lf 14832803989) (lf 1080987067548958766) (lf 14832803989) (lf 14832803989)) (node (lf 2056403) (lf 8781532959386884407304) (lf 2056403) (lf 2056403))) (node (node (lf 981886983952629915) (lf 3441021) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35738222026805) (lf 1135033559599251558) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718605909) (lf 1135032463845720164) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889607261) (lf 8781496933888400261134) (lf 70926889607261) (lf 70926889607261)))) (node (node (node (lf 1597575) (lf 141304224686273) (lf 8707601877799440515098) (lf 1597575)) (node (lf 15503581351) (lf 1026927928699289640) (lf 15503581351) (lf 15503581351)) (node (lf 1153027620231119024) (lf 8264925058224903012382) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6778560549) (lf 12617932860) (lf 6778560549) (lf 6778560549))) (node (node (lf 10537279621) (lf 3309867) (lf 129757271130206) (lf 10537279621)) (node (lf 131403384938639) (lf 117661167542358) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695823) (lf 1008901980485435436) (lf 1695823) (lf 1695823)) (node (lf 1135039063399416036) (lf 8707502788712033533960) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5838675991) (lf 3195229) (lf 8781641078763290329156) (lf 5838675991)) (node (lf 1515687) (lf 1035920282936459304) (lf 1515687) (lf 1515687)) (node (lf 15101255893) (lf 9371972909123995729972) (lf 15101255893) (lf 15101255893)) (node (lf 7852433461) (lf 5682263785514463297550) (lf 7852433461) (lf 7852433461))) (node (node (lf 14832345237) (lf 107215269789760) (lf 14832345237) (lf 14832345237)) (node (lf 33538661785629) (lf 8264852999531353325596) (lf 33538661785629) (lf 33538661785629)) (node (lf 9298167940976811344076) (lf 1080987070233313366) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 139105067180253) (lf 1071934784022380558) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1220741) (lf 3318163) (lf 103365099356196) (lf 1220741)) (node (lf 101716705222821) (lf 16106676268) (lf 101716705222821) (lf 101716705222821)) (node (lf 125907840344261) (lf 1008898681950535720) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 14898937907) (lf 1892455) (lf 1892455))) (node (node (lf 783713206245908614) (lf 3424567) (lf 8707745998485074772004) (lf 783713206245908614)) (node (lf 1369129474381414440) (lf 1144030866671910996) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16040714383) (lf 109964048203820) (lf 16040714383) (lf 16040714383)) (node (lf 140203907735759) (lf 8781343808202534502408) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10330428896601853558792) (lf 3178857) (lf 1071978764487606352) (lf 10330428896601853558792)) (node (lf 3825639449) (lf 109962840899630) (lf 3825639449) (lf 3825639449)) (node (lf 16711950537) (lf 9150611983537613340730) (lf 16711950537) (lf 16711950537)) (node (lf 2040055) (lf 8191048001141289992206) (lf 2040055) (lf 2040055))) (node (node (lf 122606218043535) (lf 1008913529116033048) (lf 122606218043535) (lf 122606218043535)) (node (lf 1135012671898730676) (lf 783712100156801052) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 105785658228184424395685918) (lf 9298194966416557129828) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9445872513899808129212) (lf 9932767252) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10134560903) (lf 3326223) (lf 130853695766576) (lf 10134560903)) (node (lf 7181131823) (lf 878304193998700596) (lf 7181131823) (lf 7181131823)) (node (lf 8486430125394151096454) (lf 8265006128515753967656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121016361) (lf 891811143516471332) (lf 8121016361) (lf 8121016361))) (node (node (lf 14161191059) (lf 3195205) (lf 7305793455477668479024) (lf 14161191059)) (node (lf 1080969475564830864) (lf 131956697751652) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8043744303020015894674) (lf 1026943867054456876) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731837104) (lf 738665111048454152) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 50029859659795) (lf 3359091) (lf 50029859659795) (lf 50029859659795)) (node (lf 16711622809) (lf 136352864796792) (lf 16711622809) (lf 16711622809)) (node (lf 6376087579) (lf 9298276011418640646208) (lf 6376087579) (lf 6376087579)) (node (lf 8389615675) (lf 7305649321597894688782) (lf 8389615675) (lf 8389615675))) (node (node (lf 55528894308389) (lf 1008913529384468508) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575611) (lf 1135017067730141212) (lf 12953575611) (lf 12953575611)) (node (lf 9371950412022486253726) (lf 882803942382665736) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 140203773386943) (lf 792714903646765076) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 286727) (lf 141304359002353) (lf 107762474844186) (lf 286727)) (node (lf 1026919682362613892) (lf 1116999920575774750) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 11806492703664571351088) (lf 1144046257217454108) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15772475619) (lf 12013748250) (lf 15772475619) (lf 15772475619))) (node (node (lf 110511187370117) (lf 3490079) (lf 129755660517446) (lf 110511187370117)) (node (lf 3288719375) (lf 1144021520219095098) (lf 3288719375) (lf 3288719375)) (node (lf 1794255) (lf 9371954888128416448552) (lf 1794255) (lf 1794255)) (node (lf 1639378441399517284) (lf 135805524607056) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 117108525703317) (lf 3342673) (lf 8707755018878469062716) (lf 117108525703317)) (node (lf 134702322458773) (lf 756691608480841758) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206597) (lf 9297996781644673400884) (lf 134705007206597) (lf 134705007206597)) (node (lf 1728691) (lf 8707754990291166740488) (lf 1728691) (lf 1728691))) (node (node (lf 33537051025429) (lf 3408255) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064504365) (lf 1135043455203901560) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057693) (lf 1144040762612105318) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889361469) (lf 8707745986390446866446) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 873787397950718084) (lf 141303956119745) (lf 8191147086930162090010) (lf 873787397950718084)) (node (lf 26940786663433) (lf 1135014319756378152) (lf 26940786663433) (lf 26940786663433)) (node (lf 581699) (lf 1026930676807270430) (lf 581699) (lf 581699)) (node (lf 130307497681061) (lf 13154312260) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 13691388036) (lf 3178801) (lf 140753327095916) (lf 13691388036)) (node (lf 1071953480082833550) (lf 16107765955) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436465167) (lf 837768490630152236) (lf 5436465167) (lf 5436465167)) (node (lf 1135039063399366860) (lf 6051198663690790535176) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 10671562903) (lf 3342685) (lf 999907975236288582) (lf 10671562903)) (node (lf 1466535) (lf 98965710602284) (lf 1466535) (lf 1466535)) (node (lf 15101255881) (lf 9150449853951027707962) (lf 15101255881) (lf 15101255881)) (node (lf 16712114357) (lf 7231790287708884205582) (lf 16712114357) (lf 16712114357))) (node (node (lf 1302559) (lf 136352529252472) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899919622172) (lf 756690502258327580) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9298154428528259072156) (lf 1144046261109768278) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224719069) (lf 8707863079980758712334) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 120957285662756) (lf 13221666949)) (node (lf 6789194545579406164104) (lf 139651063988268) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412670170696942895236) (lf 1134999473395957800) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 15839158380) (lf 6912794663) (lf 6912794663))) (node (node (lf 927837191354310790) (lf 3506491) (lf 990882084149657636) (lf 927837191354310790)) (node (lf 106114751783057) (lf 131955758227542) (lf 106114751783057) (lf 106114751783057)) (node (lf 184724396580942) (lf 1144019866924613676) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762366017742) (lf 107761266884616) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1261038683667218440) (lf 3195245) (lf 8781650099156684619868) (lf 1261038683667218440)) (node (lf 8120705081) (lf 837768496401563700) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867253227720) (lf 1026930679088971840) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2039929) (lf 103363622961166) (lf 2039929) (lf 2039929))) (node (node (lf 999903581552459926) (lf 1116999920173121560) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1135012671898681500) (lf 109961632120860) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 140202833862863) (lf 1144046262183510118) (lf 140202833862863) (lf 140202833862863)) (node (lf 70927023726687) (lf 130851816718356) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 11208351879) (lf 3277077) (lf 12617121852) (lf 11208351879)) (node (lf 1342130966965354530) (lf 1008913530995081268) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 110514274869385) (lf 9371810772940340330536) (lf 110514274869385) (lf 110514274869385)) (node (lf 197920146898984) (lf 1112511164757819428) (lf 197920146898984) (lf 197920146898984))) (node (node (lf 1220629) (lf 3342661) (lf 8781532981377116962864) (lf 1220629)) (node (lf 1532083) (lf 131956831969382) (lf 1532083) (lf 1532083)) (node (lf 64327135043605) (lf 1135032458745249836) (lf 64327135043605) (lf 64327135043605)) (node (lf 958547) (lf 8781388844198808289288) (lf 958547) (lf 958547))) (node (node (lf 10404368998033204142098) (lf 3252619) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8254890043) (lf 1135023663994601556) (lf 8254890043) (lf 8254890043)) (node (lf 14832853203) (lf 1117009269243183188) (lf 14832853203) (lf 14832853203)) (node (lf 17114833147) (lf 8707601871202370748430) (lf 17114833147) (lf 17114833147))) (node (node (lf 88255274378863047984037892) (lf 1135014318951071772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325103) (lf 9150539909450900865052) (lf 12819325103) (lf 12819325103)) (node (lf 70925010329681) (lf 1112510063367127048) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445881518900173848766) (lf 8117414150532183326740) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 548899) (lf 141304358969537) (lf 122056126218266) (lf 548899)) (node (lf 6912598055) (lf 878297596123529256) (lf 6912598055) (lf 6912598055)) (node (lf 106115557171377) (lf 900812295054360606) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 135800021450778) (lf 1876069) (lf 1876069))) (node (node (lf 110512261177481) (lf 3227941) (lf 14898937936) (lf 110512261177481)) (node (lf 4228243471) (lf 1008913531800387648) (lf 4228243471) (lf 4228243471)) (node (lf 1925339) (lf 9371981909726180720680) (lf 1925339) (lf 1925339)) (node (lf 1639378441399468076) (lf 78074452492296) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 6641530511650192507012) (lf 3490133) (lf 891820483728162884) (lf 6641530511650192507012)) (node (lf 9002839869819446395028) (lf 92368640770088) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672278) (lf 9298023803242437673012) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121131109) (lf 1062924286098538504) (lf 8121131109) (lf 8121131109))) (node (node (lf 1279072875734867994) (lf 3211649) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 68723570860077) (lf 1144024266716463128) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839492374438441861148) (lf 1135043458961997944) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792889672658419772) (lf 8117459183229922230286) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4630585349) (lf 9482770506747171569856) (lf 891797393983979546) (lf 4630585349)) (node (lf 3288670245) (lf 105557613084716) (lf 3288670245) (lf 3288670245)) (node (lf 1630403) (lf 1080987066475216926) (lf 1630403) (lf 1630403)) (node (lf 130307497435301) (lf 13288529990) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1215997190170861574) (lf 3326257) (lf 8117360116132747804708) (lf 1215997190170861574)) (node (lf 26941189365801) (lf 139651400097918) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449862223) (lf 1116991671687872556) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538450182222) (lf 8781316786604770230280) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14429642899) (lf 3318163) (lf 8191345269503022563398) (lf 14429642899)) (node (lf 2023615) (lf 116557896908844) (lf 2023615) (lf 2023615)) (node (lf 14430052505) (lf 1026930678686318650) (lf 14430052505) (lf 14430052505)) (node (lf 16443547861) (lf 8191020979543525720078) (lf 16443547861) (lf 16443547861))) (node (node (lf 52231030431759) (lf 878288798956634136) (lf 52231030431759) (lf 52231030431759)) (node (lf 139101174472891) (lf 900812294920142876) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332690001951) (lf 1117024664016584800) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224522429) (lf 693635711844433940) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1543577607) (lf 3227913) (lf 140748495257636) (lf 1543577607)) (node (lf 828759099802173576) (lf 954870335063883822) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12027664488512300269574) (lf 900818892795314216) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407143297191) (lf 15973376110) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456905) (lf 3277117) (lf 1153011673150914596) (lf 11879456905)) (node (lf 132504104607913) (lf 1026943873429831776) (lf 132504104607913) (lf 132504104607913)) (node (lf 6107603027) (lf 16107765804) (lf 6107603027) (lf 6107603027)) (node (lf 9372026984762097385646) (lf 122054918258696) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10268893321) (lf 3342701) (lf 10268893321) (lf 10268893321)) (node (lf 12416622761) (lf 1116994971833925690) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867253129368) (lf 1080987068756918336) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17249018101) (lf 120955809267726) (lf 17249018101) (lf 17249018101))) (node (node (lf 303139) (lf 878294296783290396) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 9150368772665060474908) (lf 4362592287) (lf 4362592287)) (node (lf 122610245099679) (lf 806222407751811080) (lf 122610245099679) (lf 122610245099679)) (node (lf 115457138711701987074490430) (lf 7305649324896429572116) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 7305658333200028598407) (lf 3424537) (lf 130854501072956) (lf 7305658333200028598407)) (node (lf 7315267629) (lf 1116999922052169780) (lf 7315267629) (lf 7315267629)) (node (lf 647235) (lf 1035937876733116456) (lf 647235) (lf 647235)) (node (lf 893035) (lf 882808893070671932) (lf 893035) (lf 893035))) (node (node (lf 46731190542357) (lf 3293511) (lf 8781541988576371720240) (lf 46731190542357)) (node (lf 33538930286613) (lf 136355549569144) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308438262509764628) (lf 139654083887148) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2056437) (lf 8117360100739585015816) (lf 2056437) (lf 2056437))) (node (node (lf 87421711769747) (lf 3449251) (lf 87421711769747) (lf 87421711769747)) (node (lf 105016045559963) (lf 131956428898400) (lf 105016045559963) (lf 105016045559963)) (node (lf 16846151899) (lf 1026943873765376096) (lf 16846151899) (lf 16846151899)) (node (lf 17114816747) (lf 7305703364793423233038) (lf 17114816747) (lf 17114816747))) (node (node (lf 99517145063587) (lf 878297595452440606) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325167) (lf 9150548916650155622428) (lf 17114325167) (lf 17114325167)) (node (lf 1585337444088905808) (lf 16577052686) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 70927023841377) (lf 8117459186528457113620) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1335429) (lf 141304224751857) (lf 6493992588950267789338) (lf 1335429)) (node (lf 15503532199) (lf 109964250382376) (lf 15503532199) (lf 15503532199)) (node (lf 869299194305118384) (lf 1008893184392396830) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852630117) (lf 16577232932) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379454313395251101828) (lf 3162411) (lf 122060555403356) (lf 7379454313395251101828)) (node (lf 97318524477583) (lf 1116999922857476160) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679557) (lf 9372062974519473537064) (lf 1679557) (lf 1679557)) (node (lf 132507057823949) (lf 7231763262812585050120) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7822230220957683957892) (lf 3424599) (lf 1062957271447371844) (lf 7822230220957683957892)) (node (lf 516119) (lf 864783497096069160) (lf 516119) (lf 516119)) (node (lf 14967038151) (lf 8486511179185817124916) (lf 14967038151) (lf 14967038151)) (node (lf 8389566549) (lf 9445723832432693313544) (lf 8389566549) (lf 8389566549))) (node (node (lf 12684861595) (lf 13087408172) (lf 12684861595) (lf 12684861595)) (node (lf 68723839311925) (lf 711654505984540700) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103322218709) (lf 1080987070099095636) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792886373586534460) (lf 9445624756539425865742) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1122437) (lf 3162371) (lf 1071941381092147226) (lf 1122437)) (node (lf 89462576903014139050622984) (lf 117660831105068) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1459221260487139394) (lf 837761893560320040) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1062975421309026468) (lf 974928) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 9961593105864873598982) (lf 3506485) (lf 8781496945983028166692) (lf 9961593105864873598982)) (node (lf 11215908654132681343016) (lf 1035944475614822484) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16040714439) (lf 1008908577555300396) (lf 16040714439) (lf 16040714439)) (node (lf 110621361574202983892762670) (lf 7305604282303086018568) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7895918115861830975622) (lf 3440993) (lf 999920069864292432) (lf 7895918115861830975622)) (node (lf 9076653869361316282518) (lf 16107307052) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101239449) (lf 8486511182484352008250) (lf 15101239449) (lf 15101239449)) (node (lf 991351) (lf 6936669404126758780942) (lf 991351) (lf 991351))) (node (node (lf 122606218076311) (lf 878307490654584856) (lf 122606218076311) (lf 122606218076311)) (node (lf 139101174472885) (lf 8412471988117571960860) (lf 139101174472885) (lf 139101174472885)) (node (lf 69825364451359) (lf 9372063005305799114848) (lf 69825364451359) (lf 69825364451359)) (node (lf 139104127525053) (lf 96766955749396) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 2617368583) (lf 3211535) (lf 11811815472) (lf 2617368583)) (node (lf 7181033517) (lf 131954482987054) (lf 7181033517) (lf 7181033517)) (node (lf 127007083520135) (lf 8264979106917989695528) (lf 127007083520135) (lf 127007083520135)) (node (lf 1108016365720617126) (lf 1112485875990003748) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1812111379) (lf 3440961) (lf 9445723847825856102436) (lf 1812111379)) (node (lf 1080969475564880040) (lf 1117015865977405536) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14295916691) (lf 131955623100460) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363505) (lf 6493992579054663139336) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12416393353) (lf 3260783) (lf 12416393353) (lf 12416393353)) (node (lf 12953526425) (lf 123158725263456) (lf 12953526425) (lf 12953526425)) (node (lf 6241869907) (lf 9298185939426093072448) (lf 6241869907) (lf 6241869907)) (node (lf 2056315) (lf 140747018862606) (lf 2056315) (lf 2056315))) (node (node (lf 1351717) (lf 878307490923020316) (lf 1351717) (lf 1351717)) (node (lf 8523341883) (lf 1008916278163537948) (lf 8523341883) (lf 8523341883)) (node (lf 8265145767599913156766) (lf 12013600776) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358887647) (lf 8707601874500905631764) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1188963496369373188) (lf 3195163) (lf 120959433146436) (lf 1188963496369373188)) (node (lf 33538393350181) (lf 109964250529850) (lf 33538393350181) (lf 33538393350181)) (node (lf 876611) (lf 1144024267790204968) (lf 876611) (lf 876611)) (node (lf 16040960235) (lf 107764152664132) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980732527781374738436) (lf 3260747) (lf 1071953475720052784) (lf 83418980732527781374738436)) (node (lf 93091568007182266614972436) (lf 1144050657881211000) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 121510330785989) (lf 1080969475362652206) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056439) (lf 882780299124572168) (lf 2056439) (lf 2056439))) (node (node (lf 102815008776339) (lf 3219847) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224227824150620029082) (lf 131956697333860) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 1144037464077221984) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 8781442890692871716878) (lf 16846119099) (lf 16846119099))) (node (node (lf 125906229469349) (lf 109964250300446) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356260913) (lf 9150593952646429409308) (lf 35738356260913) (lf 35738356260913)) (node (lf 17248821469) (lf 98416223453204) (lf 17248821469) (lf 17248821469)) (node (lf 70927023611969) (lf 1071938082557263892) (lf 70927023611969) (lf 70927023611969)))))) (node (node (node (node (node (lf 286725) (lf 14167680482238421467232) (lf 90170288537626) (lf 286725)) (node (lf 1026913085091496068) (lf 1026927928028200990) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 11806492703664705601592) (lf 1080990364875931676) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15504023779) (lf 1112518860265586708) (lf 15504023779) (lf 15504023779))) (node (node (lf 92918464454791) (lf 3490077) (lf 13288210502) (lf 92918464454791)) (node (lf 1433647) (lf 131954483085370) (lf 1433647) (lf 1433647)) (node (lf 1794253) (lf 1080987067146305576) (lf 1794253) (lf 1794253)) (node (lf 1126030764565946594) (lf 135802974240838) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 99516339626131) (lf 3244369) (lf 8117450201319434911804) (lf 99516339626131)) (node (lf 103915996881045) (lf 1116978479159509020) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443416773) (lf 1144046258425413678) (lf 16443416773) (lf 16443416773)) (node (lf 2056371) (lf 9445615746041636225032) (lf 2056371) (lf 2056371))) (node (node (lf 981886983818403986) (lf 3539325) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738222026797) (lf 136355549151352) (lf 35738222026797) (lf 35738222026797)) (node (lf 51133398294557) (lf 1144039663100477540) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926889558125) (lf 882783597659455502) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1335443) (lf 141304224555201) (lf 8781388854094412939290) (lf 1335443)) (node (lf 15503515783) (lf 1035935127954047016) (lf 15503515783) (lf 15503515783)) (node (lf 1153027620096901296) (lf 1080959578684112926) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 64328745918533) (lf 16577429564) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 13758603409) (lf 3326251) (lf 130856782774366) (lf 13758603409)) (node (lf 131404458745999) (lf 123158725681248) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436465223) (lf 131953072652332) (lf 5436465223) (lf 5436465223)) (node (lf 1080994218402152652) (lf 8781289765007005958152) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 2080563219) (lf 3244381) (lf 9445723865418042146884) (lf 2080563219)) (node (lf 1515671) (lf 131952670801960) (lf 1515671) (lf 1515671)) (node (lf 14430150857) (lf 1117024661063794740) (lf 14430150857) (lf 14430150857)) (node (lf 16980582645) (lf 81373390077966) (lf 16980582645) (lf 16980582645))) (node (node (lf 121508719730837) (lf 13423370384) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570810925) (lf 8412426952121298173980) (lf 68723570810925) (lf 68723570810925)) (node (lf 8265136760400524181660) (lf 1080990368768245846) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 139105067180221) (lf 8191345238716696985614) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1351813) (lf 3326211) (lf 107763145932836) (lf 1351813)) (node (lf 97318121808009) (lf 16107724844) (lf 97318121808009) (lf 97318121808009)) (node (lf 125908377215173) (lf 1026913080728453160) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913024071) (lf 14899634270) (lf 6913024071) (lf 6913024071))) (node (node (lf 927828394321764486) (lf 3506487) (lf 891802891542118436) (lf 927828394321764486)) (node (lf 106114751783081) (lf 1008923977362178134) (lf 106114751783081) (lf 106114751783081)) (node (lf 184724396580942) (lf 1008911876090232876) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735727) (lf 90169080578056) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1261021641035644936) (lf 3211625) (lf 1071986461069115472) (lf 1261021641035644936)) (node (lf 8120639541) (lf 1008901983707070510) (lf 8120639541) (lf 8120639541)) (node (lf 15101141145) (lf 9298194943326812946490) (lf 15101141145) (lf 15101141145)) (node (lf 2089207) (lf 8707556835206096961550) (lf 2089207) (lf 2089207))) (node (node (lf 122608365592719) (lf 1026927927625547800) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401697948) (lf 810733698323677212) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140202833862875) (lf 9371981942711529554020) (lf 140202833862875) (lf 140202833862875)) (node (lf 9335178535360133824700) (lf 120956211920916) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208302727) (lf 3178773) (lf 140749300564016) (lf 11208302727)) (node (lf 1342104577880981538) (lf 878307492533633076) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 8486466154191170060422) (lf 8412580081105698816040) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8120999977) (lf 1112497970618089508) (lf 8120999977) (lf 8120999977))) (node (node (lf 10403111059) (lf 3227973) (lf 882802289357127728) (lf 10403111059)) (node (lf 434227) (lf 1117018065000661092) (lf 434227) (lf 434227)) (node (lf 1744981) (lf 131956428505132) (lf 1744981) (lf 1744981)) (node (lf 140753663541424) (lf 8117306057544056471560) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 50031738740763) (lf 3391859) (lf 50031738740763) (lf 50031738740763)) (node (lf 9150449853405299277976) (lf 138551888052348) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6107586587) (lf 9372062987713613070400) (lf 6107586587) (lf 6107586587)) (node (lf 8523833435) (lf 738668409583337486) (lf 8523833435) (lf 8523833435))) (node (node (lf 55528894341157) (lf 1026927927893983260) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575599) (lf 1144024266984898588) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 98415418146824) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106334) (lf 8191147083631627206676) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 548871) (lf 141304359002337) (lf 108861986488346) (lf 548871)) (node (lf 1368103) (lf 1135014319085289502) (lf 1368103) (lf 1368103)) (node (lf 106115691421873) (lf 9298275991627431346204) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007331) (lf 10335739930) (lf 15504007331) (lf 15504007331))) (node (node (lf 110512261111941) (lf 3522847) (lf 130855172161606) (lf 110512261111941)) (node (lf 7449485359) (lf 109964250579008) (lf 7449485359) (lf 7449485359)) (node (lf 1925327) (lf 1080989266169593896) (lf 1925327) (lf 1925327)) (node (lf 1639370194860933164) (lf 135805658841168) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 99516071190661) (lf 3375445) (lf 8781541995173441486908) (lf 99516071190661)) (node (lf 6936804533563976614036) (lf 1026907586123563038) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 8412580087702768582708) (lf 121510330671253) (lf 121510330671253)) (node (lf 9224480056518695862450) (lf 8781541966586139164680) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129237069845) (lf 3441023) (lf 51129237069845) (lf 51129237069845)) (node (lf 33539064504349) (lf 900812294651707416) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718556701) (lf 136355549610104) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366109) (lf 8781532962685419290638) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1089541) (lf 141303419248833) (lf 8781442897289941483546) (lf 1089541)) (node (lf 2751782921) (lf 1144021519011135528) (lf 2751782921) (lf 2751782921)) (node (lf 680003) (lf 131954818400286) (lf 680003) (lf 680003)) (node (lf 125909316706469) (lf 16577495108) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 13691486352) (lf 3211569) (lf 140753461313646) (lf 13691486352)) (node (lf 1071961176731410574) (lf 136352865214584) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6375989319) (lf 864790088797028396) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 7305577260705321746440) (lf 1957999) (lf 1957999))) (node (node (lf 10268893319) (lf 3162463) (lf 1062958370958999622) (lf 10268893319)) (node (lf 1466519) (lf 102264245534764) (lf 1466519) (lf 1466519)) (node (lf 16711950551) (lf 9298023806540972556346) (lf 16711950551) (lf 16711950551)) (node (lf 16980549861) (lf 7305577264003856629774) (lf 16980549861) (lf 16980549861))) (node (node (lf 17044242358287) (lf 138551552508028) (lf 17044242358287) (lf 17044242358287)) (node (lf 95509714816837451367415836) (lf 6420223628153316507676) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9298167940976408625308) (lf 9298185957018279116896) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224719037) (lf 8781650056275731136526) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 122056797306916) (lf 13221798021)) (node (lf 828759099802173604) (lf 878304193596047406) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8412670172895966150788) (lf 1144006672784916520) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563297027211302) (lf 15838666860) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9731956873) (lf 3522875) (lf 999889283538616356) (lf 9731956873)) (node (lf 132504104607919) (lf 1117010368419266646) (lf 132504104607919) (lf 132504104607919)) (node (lf 22549364817) (lf 123158724870188) (lf 22549364817) (lf 22549364817)) (node (lf 9372026984762366017710) (lf 108860778528776) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1261038683667202056) (lf 3244397) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 8120639529) (lf 864790094165835828) (lf 8120639529) (lf 8120639529)) (node (lf 1008923978503880856) (lf 131954818678848) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8658034805) (lf 107761669537806) (lf 8658034805) (lf 8658034805))) (node (node (lf 999903581552459918) (lf 1135014318682636312) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564735) (lf 954848888547016732) (lf 1564735) (lf 1564735)) (node (lf 123710025097375) (lf 1135043461646352504) (lf 123710025097375) (lf 123710025097375)) (node (lf 115457138711704186634747998) (lf 6493992585651732906004) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 13355835527) (lf 3293461) (lf 120958896275516) (lf 13355835527)) (node (lf 1342130966965370914) (lf 1026927929504596020) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 13490512009) (lf 954873083440300072) (lf 13490512009) (lf 13490512009)) (node (lf 197920146882600) (lf 1112518861339328548) (lf 197920146882600) (lf 197920146882600))) (node (node (lf 29138736029715) (lf 3162439) (lf 891809488611885104) (lf 29138736029715)) (node (lf 1466531) (lf 1117019164512288870) (lf 1466531) (lf 1466531)) (node (lf 12544308438262509879364) (lf 131956831207468) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007699) (lf 9445471630853560107016) (lf 1007699) (lf 1007699))) (node (node (lf 10404369013426501156891) (lf 3375481) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4228341787) (lf 1117010364996714582) (lf 4228341787) (lf 4228341787)) (node (lf 16846135515) (lf 1135023667752697940) (lf 16846135515) (lf 16846135515)) (node (lf 16980599019) (lf 8781388847497343172622) (lf 16980599019) (lf 16980599019))) (node (node (lf 88255274414891845003001860) (lf 1144021518205829148) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819325087) (lf 9298113862040845713436) (lf 12819325087) (lf 12819325087)) (node (lf 70925010313297) (lf 9529876494) (lf 70925010313297) (lf 70925010313297)) (node (lf 9408965512754617893054) (lf 882786896194338836) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 9518817198302440767492) (lf 141304358904033) (lf 129752707727386) (lf 9518817198302440767492)) (node (lf 11342766243) (lf 878300894658461736) (lf 11342766243) (lf 11342766243)) (node (lf 141300197728441) (lf 1080956280149180446) (lf 141300197728441) (lf 141300197728441)) (node (lf 6778806341) (lf 11006271524) (lf 6778806341) (lf 6778806341))) (node (node (lf 110512261243017) (lf 3309861) (lf 15838576720) (lf 110512261243017)) (node (lf 7449600047) (lf 1026927930309902400) (lf 7449600047) (lf 7449600047)) (node (lf 1053962173398220994) (lf 1117024660258488360) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 139104396091627) (lf 6051171642093026263048) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7822122132367603810436) (lf 3539285) (lf 8707755023276515573828) (lf 7822122132367603810436)) (node (lf 9002857884217955877012) (lf 783718703803252776) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104419007622332438) (lf 9371810779537410097204) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121131093) (lf 1152996279988125704) (lf 8121131093) (lf 8121131093))) (node (node (lf 10537361557) (lf 3309953) (lf 10537361557) (lf 10537361557)) (node (lf 68723570860061) (lf 1080987066072563736) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839492372788973043740) (lf 1144050658216755320) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852675792889672658288700) (lf 8191246159524894654478) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2483200005) (lf 9482770506746634698944) (lf 990876586591518746) (lf 2483200005)) (node (lf 2751766537) (lf 107215269134380) (lf 2751766537) (lf 2751766537)) (node (lf 1728707) (lf 1080990365010149406) (lf 1728707) (lf 1728707)) (node (lf 134705543946405) (lf 16577511494) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1216014782356905990) (lf 3375413) (lf 8191147092427720228900) (lf 1216014782356905990)) (node (lf 35737416622125) (lf 963886881576763476) (lf 35737416622125) (lf 35737416622125)) (node (lf 6375989263) (lf 1135006070465789996) (lf 6375989263) (lf 6375989263)) (node (lf 13503516619794991923246) (lf 84671522357256) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10671546503) (lf 3342687) (lf 8707854103567829532742) (lf 10671546503)) (node (lf 1368215) (lf 123154966773804) (lf 1368215) (lf 1368215)) (node (lf 16711868569) (lf 1117002671233892410) (lf 16711868569) (lf 16711868569)) (node (lf 16443547829) (lf 8707529813608332689422) (lf 16443547829) (lf 16443547829))) (node (node (lf 10551960982613777399830) (lf 878294296514854936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 103916399665309) (lf 7822176177757792567324) (lf 103916399665309) (lf 103916399665309)) (node (lf 69825498701855) (lf 1135039062526099552) (lf 69825498701855) (lf 69825498701855)) (node (lf 139104664527069) (lf 8117261028144852451348) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2617319431) (lf 3293449) (lf 103365904662576) (lf 2617319431)) (node (lf 828759099802157192) (lf 1008913530592428078) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 12027736546106338197510) (lf 8412526037910170271784) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1108016365720846534) (lf 15972884590) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 96766755192968) (lf 3350935) (lf 8191345250811324891172) (lf 96766755192968)) (node (lf 132503030800529) (lf 1035951072684589152) (lf 132503030800529) (lf 132503030800529)) (node (lf 6107619411) (lf 136352864600108) (lf 6107619411) (lf 6107619411)) (node (lf 9372022478413690945710) (lf 129751499767816) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 101715094446217) (lf 3162479) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622745) (lf 1135009370343440442) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867118911640) (lf 9150593972437638709312) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16712114361) (lf 122055320911886) (lf 16712114361) (lf 16712114361))) (node (node (lf 11208532131) (lf 107212853051420) (lf 11208532131) (lf 11208532131)) (node (lf 8523358271) (lf 900822190524940316) (lf 8523358271) (lf 8523358271)) (node (lf 140202699612319) (lf 1112467182413004808) (lf 140202699612319) (lf 140202699612319)) (node (lf 115457101795695841518534718) (lf 738671708118220820) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1122313) (lf 3490073) (lf 140750105870396) (lf 1122313)) (node (lf 4094009381) (lf 1135014320561684532) (lf 4094009381) (lf 4094009381)) (node (lf 745551) (lf 131954818482216) (lf 745551) (lf 745551)) (node (lf 8255299691) (lf 1112496872717058108) (lf 8255299691) (lf 8255299691))) (node (node (lf 46732801155093) (lf 3162443) (lf 990888681219424304) (lf 46732801155093)) (node (lf 33538661720085) (lf 138554572824700) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832804051) (lf 1135043453861691436) (lf 14832804051) (lf 14832804051)) (node (lf 2007267) (lf 7231970428395444469768) (lf 2007267) (lf 2007267))) (node (node (lf 102815008792731) (lf 3506553) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001528627387) (lf 1117015862554853472) (lf 138001528627387) (lf 138001528627387)) (node (lf 14967070875) (lf 131956429357152) (lf 14967070875) (lf 14967070875)) (node (lf 17114816731) (lf 792711605111881742) (lf 17114816731) (lf 17114816731))) (node (node (lf 125905424130211) (lf 878300893987373086) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325151) (lf 9371909845535072895004) (lf 17114325151) (lf 17114325151)) (node (lf 15101321437) (lf 12013699092) (lf 15101321437) (lf 15101321437)) (node (lf 70927023841345) (lf 8781541973183208931348) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1597573) (lf 141304224751841) (lf 7231862351899992031258) (lf 1597573)) (node (lf 11745419427) (lf 954870334661230632) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595545776) (lf 1026907583170314270) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315693637) (lf 12013928496) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454317793297612932) (lf 3195179) (lf 129757136912476) (lf 7379454317793297612932)) (node (lf 105015240155279) (lf 1135014321366990912) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906611405) (lf 9372080988917983051816) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091597) (lf 639585919246123016) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7822230220957885309060) (lf 3490135) (lf 1071964470836330564) (lf 7822230220957885309060)) (node (lf 93696104730989123072213014) (lf 109962438246440) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967038103) (lf 1080987067951611956) (lf 14967038103) (lf 14967038103)) (node (lf 8389566517) (lf 8707863076682223829000) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832345243) (lf 95667175841838) (lf 14832345243) (lf 14832345243)) (node (lf 35738221912093) (lf 6420178592157042720796) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709890928797) (lf 9298167936022699835476) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224768237) (lf 990869989521752078) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 10000343173) (lf 3195139) (lf 8707854079378573721626) (lf 10000343173)) (node (lf 97318121824421) (lf 123158389325868) (lf 97318121824421) (lf 97318121824421)) (node (lf 1459212463387459588) (lf 864783491727196200) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1099004218327990436) (lf 2023504) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 96216999387271) (lf 3522869) (lf 882795692287361060) (lf 96216999387271)) (node (lf 1369121227842879528) (lf 131955624009812) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 13893165199) (lf 131953878057004) (lf 13893165199) (lf 13893165199)) (node (lf 140203907735787) (lf 693629114774667272) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1253401) (lf 3490145) (lf 1062970465587003472) (lf 1253401)) (node (lf 1515577) (lf 136349106503724) (lf 1515577) (lf 1515577)) (node (lf 16711852233) (lf 1080987068354265146) (lf 16711852233) (lf 16711852233)) (node (lf 1040503) (lf 7231817309306648477710) (lf 1040503) (lf 1040503))) (node (node (lf 105014032031887) (lf 109964250251288) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472861) (lf 1080956280014962716) (lf 139101174472861) (lf 139101174472861)) (node (lf 69825364418591) (lf 9372081019704308629600) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513900345131228) (lf 103364025614356) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4764852231) (lf 3244303) (lf 120958090969136) (lf 4764852231)) (node (lf 3959791651) (lf 1116999921649516590) (lf 3959791651) (lf 3959791651)) (node (lf 127008023044231) (lf 1080966176425066536) (lf 127008023044231) (lf 127008023044231)) (node (lf 9076870067985174806694) (lf 846775147242684452) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5570207763) (lf 3522881) (lf 8707863092075386617892) (lf 5570207763)) (node (lf 1080961229026295952) (lf 1135030264486920288) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14698602707) (lf 1135023662652096556) (lf 14698602707) (lf 14698602707)) (node (lf 141303419347121) (lf 6936714436824497684488) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 828746454143238280) (lf 3285391) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711688377) (lf 125357748519012) (lf 16711688377) (lf 16711688377)) (node (lf 8255152219) (lf 1117024661869101120) (lf 8255152219) (lf 8255152219)) (node (lf 8523849851) (lf 6493992582353198022670) (lf 8523849851) (lf 8523849851))) (node (node (lf 55528088969251) (lf 109964250284060) (lf 55528088969251) (lf 55528088969251)) (node (lf 4228243487) (lf 1026930676673052700) (lf 4228243487) (lf 4228243487)) (node (lf 9371954918371161194654) (lf 9127780360) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358887615) (lf 8781388850795878055956) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1188972292462395396) (lf 3244315) (lf 122058944790596) (lf 1188972292462395396)) (node (lf 59926672416805) (lf 963877535123947578) (lf 59926672416805) (lf 59926672416805)) (node (lf 876635) (lf 8265096200508301541416) (lf 876635) (lf 876635)) (node (lf 15906726115) (lf 1112511166905303108) (lf 15906726115) (lf 15906726115))) (node (node (lf 83418980840616371454885892) (lf 3293515) (lf 8191345257408394657840) (lf 83418980840616371454885892)) (node (lf 103916265447589) (lf 1144052856904466556) (lf 103916265447589) (lf 103916265447589)) (node (lf 117112149942421) (lf 1117002670428586030) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023651) (lf 8117450172732132589576) (lf 2023651) (lf 2023651))) (node (node (lf 120409073901723) (lf 3375485) (lf 120409073901723) (lf 120409073901723)) (node (lf 1126003273486450842) (lf 1117018061578109028) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1810525) (lf 1035953272043389028) (lf 1810525) (lf 1810525)) (node (lf 9372081034554964132026) (lf 7231970431693979353102) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 125905424130181) (lf 954870333990141982) (lf 125905424130181) (lf 125905424130181)) (node (lf 35738222010417) (lf 9371954881531346681884) (lf 35738222010417) (lf 35738222010417)) (node (lf 140752589668572) (lf 135799618797588) (lf 140752589668572) (lf 140752589668572)) (node (lf 70926889590881) (lf 1153002877057892372) (lf 70926889590881) (lf 70926889590881)))))) (node (node (node (node (node (lf 548869) (lf 14167680482238421270592) (lf 96767358402586) (lf 548869)) (node (lf 8412526037914533249156) (lf 1035935127282958366) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11806492703664705601584) (lf 9150620974244193681436) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15772459235) (lf 1112519959777230868) (lf 15772459235) (lf 15772459235))) (node (node (lf 92919001325703) (lf 3408159) (lf 120959567364166) (lf 92919001325703)) (node (lf 3288719399) (lf 1116999922454822970) (lf 3288719399) (lf 3288719399)) (node (lf 1925325) (lf 9150593959243499175976) (lf 1925325) (lf 1925325)) (node (lf 1941613) (lf 1112510067527876678) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670547) (lf 3260753) (lf 8781532987974186729532) (lf 117108525670547)) (node (lf 134702859460773) (lf 1134992877669023772) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295802005) (lf 7084387492795500675124) (lf 14295802005) (lf 14295802005)) (node (lf 1859795) (lf 891787498379329544) (lf 1859795) (lf 1859795))) (node (node (lf 981886983952621714) (lf 3359103) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738222026781) (lf 138554572406908) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057749) (lf 131956832010342) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889492573) (lf 8117450176030667472910) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1597587) (lf 141303956250849) (lf 7231916395095520575514) (lf 1597587)) (node (lf 8486285992611741450374) (lf 131954482937896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1597507) (lf 900822190659158046) (lf 1597507) (lf 1597507)) (node (lf 59930162274341) (lf 13153894451) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 10470162564) (lf 3375405) (lf 140752387571806) (lf 10470162564)) (node (lf 855780697969049742) (lf 125357748936804) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6376005711) (lf 1135002771930857516) (lf 6376005711) (lf 6376005711)) (node (lf 1135039063399416012) (lf 9445372551661757775880) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 5838725143) (lf 3277149) (lf 8781713136357328388164) (lf 5838725143)) (node (lf 2023609) (lf 1116985076229275688) (lf 2023609) (lf 2023609)) (node (lf 16711868629) (lf 1144046258828066868) (lf 16711868629) (lf 16711868629)) (node (lf 16712114405) (lf 6051198666989325418510) (lf 16712114405) (lf 16712114405))) (node (node (lf 14832607389) (lf 123158389719136) (lf 14832607389) (lf 14832607389)) (node (lf 68723570810909) (lf 9150296715071022415900) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976811344028) (lf 9150621006130030886998) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139105067049149) (lf 8707854072781503954958) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1613957) (lf 3416479) (lf 108862657576996) (lf 1613957)) (node (lf 101716168319113) (lf 136352529055788) (lf 101716168319113) (lf 101716168319113)) (node (lf 7822338331541218279556) (lf 131952669982760) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913024039) (lf 16577708126) (lf 6913024039) (lf 6913024039))) (node (node (lf 927837190414786694) (lf 3522871) (lf 8117459195324550135844) (lf 927837190414786694)) (node (lf 97318524493969) (lf 1026938375871692886) (lf 97318524493969) (lf 97318524493969)) (node (lf 184724396580942) (lf 1116998268757737516) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773485287) (lf 96766150443016) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1261038683667218452) (lf 3309929) (lf 1153051255569743952) (lf 1261038683667218452)) (node (lf 4362543145) (lf 131953073455150) (lf 4362543145) (lf 4362543145)) (node (lf 16711950489) (lf 1117024661466447930) (lf 16711950489) (lf 16711950489)) (node (lf 2023655) (lf 90169483231246) (lf 2023655) (lf 2023655))) (node (node (lf 855771350710796430) (lf 1035935126880305176) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1135012671898730652) (lf 837755296490553372) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 123710025195679) (lf 1117024664285020260) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445872510601273245884) (lf 122055723565076) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13355786375) (lf 3195157) (lf 107764756545596) (lf 13355786375)) (node (lf 1342130966160048162) (lf 109964250480692) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 8486466157489704943750) (lf 1080969474959999016) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 197920146899044) (lf 135800692539428) (lf 197920146899044) (lf 197920146899044))) (node (node (lf 14161240211) (lf 3260741) (lf 8117450194722365145136) (lf 14161240211)) (node (lf 483379) (lf 1135032463510175844) (lf 483379) (lf 483379)) (node (lf 46734814781461) (lf 1135030259721961516) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753663525040) (lf 8191093033839028895752) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 50031738707987) (lf 3506547) (lf 50031738707987) (lf 50031738707987)) (node (lf 1531963) (lf 139651399680126) (lf 1531963) (lf 1531963)) (node (lf 8255135771) (lf 9372081002112122585152) (lf 8255135771) (lf 8255135771)) (node (lf 8523833403) (lf 8117306060842591354894) (lf 8523833403) (lf 8523833403))) (node (node (lf 88253503491431971867082756) (lf 131954482839580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575583) (lf 8412670146501176623132) (lf 12953575583) (lf 12953575583)) (node (lf 53332690051153) (lf 135798813491208) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445881521099734106302) (lf 7231970434992514236436) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 286739) (lf 141304359002305) (lf 10335420442) (lf 286739)) (node (lf 3154452519) (lf 1144021518340046878) (lf 3154452519) (lf 3154452519)) (node (lf 141300197744829) (lf 9372062967922403770396) (lf 141300197744829) (lf 141300197744829)) (node (lf 15772442787) (lf 16577151002) (lf 15772442787) (lf 15772442787))) (node (node (lf 92919001391241) (lf 3178789) (lf 140750776959046) (lf 92919001391241)) (node (lf 61026184060943) (lf 954870336271843392) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794243) (lf 1080990365681238056) (lf 1794243) (lf 1794243)) (node (lf 1639378441399517228) (lf 140754065293392) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 117110136316053) (lf 3391829) (lf 8781641074365243818044) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 131951999713310) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 1080969475765305396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 990866690986868744) (lf 2007157) (lf 2007157))) (node (node (lf 51131384569883) (lf 3506559) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860085) (lf 131951596240920) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492374438441861204) (lf 138554572865660) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68726792364093) (lf 9445615749340171108366) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1409359877) (lf 9482770506747171700960) (lf 7231970438291049119770) (lf 1409359877)) (node (lf 31339370061861) (lf 107214463729708) (lf 31339370061861) (lf 31339370061861)) (node (lf 811075) (lf 1117002669354844190) (lf 811075) (lf 811075)) (node (lf 134706081079493) (lf 13288128563) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 13691486340) (lf 3244337) (lf 7231916400593078714404) (lf 13691486340)) (node (lf 8781505959783715618958) (lf 138551888470140) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449731143) (lf 1008905279020367916) (lf 7449731143) (lf 7449731143)) (node (lf 69826438324271) (lf 666607517010395144) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14429659287) (lf 3211615) (lf 1071965570347958342) (lf 14429659287)) (node (lf 1564839) (lf 105562780467244) (lf 1564839) (lf 1564839)) (node (lf 15101255833) (lf 9371810782835944980538) (lf 15101255833) (lf 15101255833)) (node (lf 16980549845) (lf 666610815545278478) (lf 16980549845) (lf 16980549845))) (node (node (lf 34636696870927) (lf 139651064135806) (lf 34636696870927) (lf 34636696870927)) (node (lf 106115557187765) (lf 6862945485923151052828) (lf 106115557187765) (lf 106115557187765)) (node (lf 1826911) (lf 1080990369439334496) (lf 1826911) (lf 1826911)) (node (lf 141304224653533) (lf 9445732842930482954254) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1105927) (lf 3178761) (lf 129753378816036) (lf 1105927)) (node (lf 792726454291169416) (lf 878307492130979886) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1630279) (lf 900815594260381736) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 16577822828) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879456911) (lf 3178813) (lf 1062939679261327396) (lf 11879456911)) (node (lf 132503030849681) (lf 1135024766928781398) (lf 132503030849681) (lf 132503030849681)) (node (lf 1728595) (lf 125357748158508) (lf 1728595) (lf 1728595)) (node (lf 8855513644349823500462) (lf 9127460872) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 84122774184073) (lf 3260781) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120639513) (lf 864793392700719162) (lf 8120639513) (lf 8120639513)) (node (lf 1117015867253227672) (lf 1144024269400817728) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8658034745) (lf 108861181181966) (lf 8658034745) (lf 8658034745))) (node (node (lf 999903581552427150) (lf 1144021517937393688) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592315) (lf 1008892084880769052) (lf 4362592315) (lf 4362592315)) (node (lf 140202833862815) (lf 1144050660901109880) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457138711704186634747966) (lf 6936714443421567451156) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13355901063) (lf 3375385) (lf 122058407919676) (lf 13355901063)) (node (lf 3288703013) (lf 1035935128759353396) (lf 3288703013) (lf 3288703013)) (node (lf 13490495625) (lf 1008916278968844328) (lf 13490495625) (lf 13490495625)) (node (lf 1925227) (lf 135801497845808) (lf 1925227) (lf 1925227))) (node (node (lf 46730922074131) (lf 3211591) (lf 8117459201921619902512) (lf 46730922074131)) (node (lf 1466515) (lf 1135033563021803622) (lf 1466515) (lf 1466515)) (node (lf 12544308438262509879316) (lf 136355548954668) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 111830139851395718072385586) (lf 7231916385199915925512) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404369013426366930962) (lf 3408249) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8254873627) (lf 1026943870007279712) (lf 8254873627) (lf 8254873627)) (node (lf 14832853147) (lf 1144030867007455316) (lf 14832853147) (lf 14832853147)) (node (lf 16980599003) (lf 9445471634152094990350) (lf 16980599003) (lf 16980599003))) (node (node (lf 88255274414894044026257412) (lf 878294296917508126) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325179) (lf 8265105201110486532124) (lf 17114325179) (lf 17114325179)) (node (lf 1585337444088922204) (lf 12013649934) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105473) (lf 8117450179329202356244) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1106053) (lf 141304358904001) (lf 130852219371546) (lf 1106053)) (node (lf 11745435815) (lf 878304193193394216) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728433) (lf 783713199668428830) (lf 141300197728433) (lf 141300197728433)) (node (lf 59930162520133) (lf 12013830180) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 6198790635083801870468) (lf 3326245) (lf 15972810832) (lf 6198790635083801870468)) (node (lf 7449468943) (lf 1035935129564659776) (lf 7449468943) (lf 7449468943)) (node (lf 14832738501) (lf 1144046258022760488) (lf 14832738501) (lf 14832738501)) (node (lf 139104127639781) (lf 6493893499862860808200) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7822230220957885309074) (lf 3359063) (lf 990899676335702084) (lf 7822230220957885309074)) (node (lf 516153) (lf 810740301567524904) (lf 516153) (lf 516153)) (node (lf 14967038163) (lf 1026930678283665460) (lf 14967038163) (lf 14967038163)) (node (lf 8121131061) (lf 8191345235418162102280) (lf 8121131061) (lf 8121131061))) (node (node (lf 103914386186389) (lf 107213659177000) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738221977645) (lf 1144046256949018648) (lf 35738221977645) (lf 35738221977645)) (node (lf 12839492374438441811996) (lf 1144052857240010876) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 114852675792889672121417788) (lf 8707754993589701623822) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630683653) (lf 9482770504547611443392) (lf 999883785980477466) (lf 4630683653)) (node (lf 3288670217) (lf 13423370284) (lf 3288670217) (lf 3288670217)) (node (lf 1859779) (lf 1117024659587399710) (lf 1859779) (lf 1859779)) (node (lf 1099008066820260036) (lf 655411) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1216014783430647814) (lf 3391797) (lf 7231970443788607258660) (lf 1216014783430647814)) (node (lf 35737416622121) (lf 1008922877850550356) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449731087) (lf 864793387331960876) (lf 7449731087) (lf 7449731087)) (node (lf 13503584176538449985582) (lf 6051225685288554807304) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14429708439) (lf 3375457) (lf 8781641079862801956934) (lf 14429708439)) (node (lf 2023591) (lf 125353990062124) (lf 2023591) (lf 2023591)) (node (lf 15101239497) (lf 1135017069743407162) (lf 15101239497) (lf 15101239497)) (node (lf 16443416757) (lf 84671925010446) (lf 16443416757) (lf 16443416757))) (node (node (lf 10551960982613777367054) (lf 878300893584719896) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 139100906021021) (lf 7895963154052764991516) (lf 139100906021021) (lf 139100906021021)) (node (lf 69825364451415) (lf 1144046261780856928) (lf 69825364451415) (lf 69825364451415)) (node (lf 139104664527037) (lf 8191048004439824875540) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4764803079) (lf 3326217) (lf 107763951239216) (lf 4764803079)) (node (lf 3154485283) (lf 1026927929101942830) (lf 3154485283) (lf 3154485283)) (node (lf 98531217821735768159698950) (lf 7084387486198430908456) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846502) (lf 16577839214) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1204243) (lf 3375425) (lf 8707854084876131860516) (lf 1204243)) (node (lf 132504104607889) (lf 131956428505155) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430150867) (lf 139651399532588) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363565) (lf 130851011411976) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10268876937) (lf 3211631) (lf 10268876937) (lf 10268876937)) (node (lf 16711622837) (lf 1008911879311720512) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 9298167925027583557696) (lf 1794139) (lf 1794139)) (node (lf 17249018041) (lf 129751902421006) (lf 17249018041) (lf 17249018041))) (node (node (lf 15235063971) (lf 878300893853155356) (lf 15235063971) (lf 15235063971)) (node (lf 4228341807) (lf 9150422815860589019164) (lf 4228341807) (lf 4228341807)) (node (lf 140202699579551) (lf 806225706286743560) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358985967) (lf 8117306064141126238228) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 22541666164743) (lf 3522841) (lf 108864805060676) (lf 22541666164743)) (node (lf 7315234853) (lf 1144021519816441908) (lf 7315234853) (lf 7315234853)) (node (lf 876623) (lf 1117002670025932840) (lf 876623) (lf 876623)) (node (lf 909419) (lf 1112497972228702268) (lf 909419) (lf 909419))) (node (node (lf 46732801187861) (lf 3195211) (lf 999895880608383024) (lf 46732801187861)) (node (lf 93091568025198314593337380) (lf 139654084452478) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916741) (lf 1144050653250650156) (lf 14295916741) (lf 14295916741)) (node (lf 2007251) (lf 7305757404690416893960) (lf 2007251) (lf 2007251))) (node (node (lf 120407194837147) (lf 3539321) (lf 120407194837147) (lf 120407194837147)) (node (lf 855787295844221082) (lf 1135030261064368224) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14698569883) (lf 1117015866312949856) (lf 14698569883) (lf 14698569883)) (node (lf 17114816699) (lf 8117360104038119899150) (lf 17114816699) (lf 17114816699))) (node (node (lf 125906229436579) (lf 878304192522305566) (lf 125906229436579) (lf 125906229436579)) (node (lf 9371810785588751483038) (lf 8412724189696705167388) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 141302345490653) (lf 16577101844) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023808609) (lf 990873288056635412) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1204359) (lf 141304224751809) (lf 738675006653104154) (lf 1204359)) (node (lf 15503515811) (lf 963877533915988008) (lf 15503515811) (lf 15503515811)) (node (lf 1153027620231151800) (lf 131951998894110) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 16577331248) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379454317793767399558) (lf 3244331) (lf 130856648556636) (lf 7379454317793767399558)) (node (lf 131404458762415) (lf 1144021520621748288) (lf 131404458762415) (lf 131404458762415)) (node (lf 1810637) (lf 837765192095219756) (lf 1810637) (lf 1810637)) (node (lf 139104127590605) (lf 8117206978352254140424) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1237015) (lf 3539287) (lf 1153029265336959044) (lf 1237015)) (node (lf 1515699) (lf 1008898685172187176) (lf 1515699) (lf 1515699)) (node (lf 14430036119) (lf 9150593965840568942644) (lf 14430036119) (lf 14430036119)) (node (lf 7852564565) (lf 9445732839631948070920) (lf 7852564565) (lf 7852564565))) (node (node (lf 121508719730843) (lf 107214061830190) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311917) (lf 900806797361922076) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103322218653) (lf 9298185950421209350228) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224768221) (lf 999877188910710798) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 11074084997) (lf 3227907) (lf 8781641055673546145818) (lf 11074084997)) (node (lf 92919941079177) (lf 125357412614188) (lf 92919941079177) (lf 92919941079177)) (node (lf 1459221259480481796) (lf 109962437427240) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9003074083391570215076) (lf 14765416540) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 96217938927759) (lf 3359031) (lf 8117450188125295378468) (lf 96217938927759)) (node (lf 1369129474381430828) (lf 1117009268907638868) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16040845519) (lf 1116994970222805036) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735783) (lf 8191047997842755108872) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13745439023113) (lf 3514795) (lf 1071977664975962192) (lf 13745439023113)) (node (lf 4362543157) (lf 810743600102408238) (lf 4362543157) (lf 4362543157)) (node (lf 14295834777) (lf 9150593969139103825978) (lf 14295834777) (lf 14295834777)) (node (lf 974951) (lf 693632413309550606) (lf 974951) (lf 974951))) (node (node (lf 122606218076303) (lf 954870333587488792) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100905971869) (lf 9297915703657241051164) (lf 139100905971869) (lf 139100905971869)) (node (lf 105785658228184424664186958) (lf 1080990369707769956) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445872513900345131196) (lf 107762072190996) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4764917767) (lf 3260687) (lf 122057602613296) (lf 4764917767)) (node (lf 7181131821) (lf 1135014320159031342) (lf 7181131821) (lf 7181131821)) (node (lf 8486466157489772093634) (lf 9297996775047603634216) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8121016421) (lf 882803944261713956) (lf 8121016421) (lf 8121016421))) (node (node (lf 10134659219) (lf 3547567) (lf 8781713118765142343716) (lf 10134659219)) (node (lf 1080969475564880016) (lf 1144037463741677664) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14430134419) (lf 1008923970718318636) (lf 14430134419) (lf 14430134419)) (node (lf 140753663541484) (lf 7231862342004387381256) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1269787) (lf 3309935) (lf 1269787) (lf 1269787)) (node (lf 12416524441) (lf 126457260146790) (lf 12416524441) (lf 12416524441)) (node (lf 6241869851) (lf 1135039060378615872) (lf 6241869851) (lf 6241869851)) (node (lf 8389615723) (lf 6936714440123032567822) (lf 8389615723) (lf 8389615723))) (node (node (lf 29140078370853) (lf 954870333855924252) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341871) (lf 1035937875927810076) (lf 8523341871) (lf 8523341871)) (node (lf 9371954918371161129118) (lf 16577003528) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 140204578824415) (lf 9445471637450629873684) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1188972293469052934) (lf 3277083) (lf 129755526299716) (lf 1188972293469052934)) (node (lf 59927477755949) (lf 1008913531397734458) (lf 59927477755949) (lf 59927477755949)) (node (lf 1486246157188972610) (lf 9298113868637915480104) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16846266603) (lf 1062957276212330564) (lf 16846266603) (lf 16846266603))) (node (node (lf 83418980840616371656237060) (lf 3342667) (lf 8707854091473201627184) (lf 83418980840616371656237060)) (node (lf 103916265447573) (lf 711654512695427100) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832804037) (lf 1144024268192858158) (lf 14832804037) (lf 14832804037)) (node (lf 2023603) (lf 8191237149027105013768) (lf 2023603) (lf 2023603))) (node (node (lf 837756402579759250) (lf 3391869) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1126004372998078618) (lf 131956831551590) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555817045) (lf 131956697792612) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072701) (lf 7305757407988951777294) (lf 2072701) (lf 2072701))) (node (node (lf 125906229436549) (lf 963877533244899358) (lf 125906229436549) (lf 125906229436549)) (node (lf 70922862567473) (lf 8486529180390187106332) (lf 70922862567473) (lf 70922862567473)) (node (lf 1859683) (lf 990873288056397844) (lf 1859683) (lf 1859683)) (node (lf 70926889590849) (lf 8191345242015231868948) (lf 70926889590849) (lf 70926889590849)))))))
set_option maxRecDepth 524288 in
private def p42537 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15a43ed92bea58315a495fc5f70bbd442e138827322154aee7a792bd1d994ae62558f4f08ee422c347894b12f6128c95c92bd25763bda95ec061019a031295dc8ad09460ffc15f82850192033476652b9a0d211dc845868f129625ec45683ff256f08dc16152b581c24762959c0e10aea0602958c477211641a413f868ea55f1334956c2c3255722c448452a98e921d142f152a7890a1204952c7490e8a1762950c32b0e12195a94cc24701394a260198623046a251e4a3843e8f5b4a2424b87ad09563d4c9529289253201b4241848125414a9694484970f5a4a8e253909aa5131eb424f907a8f5b4a643d684a7095617b49448f5b00da120c24090a7254311a48e252998f5a129494c85ed211d4a66252929920ed1eb624d87aca53f1294834529d837e403294dc1150772046294cc497094a421a3d6c7ad094a41da43fc95d10fd4a5e4bc8879252b0da40b648bd8db61b42092c16d02de049445e81b6a50f146c2ec47ada50e146c94385e5090a12042ec87db093612a484047a18f421eb4386529380ce11ac2315291854e1b52943c49b250d24a693f8928a51f120c946c2ef05da00aa945c41506754a262f69082916324cc4585287894e41f2942c0192507128405752818096125c2868446a4ff24cc4a845e1893602ba2eec5e109161772361c48d0926176a35ec6c30d7a12528f6c74507de47b23f4c7450fd149f6020846f089549ee1b08252a4f30ba4084835506210dde1758376a4ef188c8cc485990b225e442748ff91fe11fa93ac8e312050dde1f68376a4e70fa420e527180fa214e4b58852a4df216c936c97b129549ae1f48817084549a629785e2a4cf0c8c211437185ce05841b8526585ce0dc2931c3250642071a930c989130d497e2b181b102d549761988422a4b7036c0b548e392f6238a92cc8ed1291495e8df843ea4ab140c2d25253885612c402e8455016a4946478896b10b9493e49689791201237646e88df130949360ab8098917325cc45c524b81ea0be2464c9891191492610b82a706420932923c3f1054d49167a681b12015086e10d8658a4870cc40ae4847908e0be28f2c74323c9490628d85daa47f13d4386523d8e061f0291dc74306c2479291cc3f30d9d48de197832104a5488e1ac83e905a610723acc74306c21d628dcc7430eb1245e9118916917b0c748dc88889097212c45e42f985ca0be291ac7450ed61f92919c96f24632604487522f831a402a916d217029148ae2f185fca45304840a5522785d20eec1a88731062148963a391eea44726244b6522183be410290fc8db243b25cc4b8521b8e5a1f0290cc14b242f21244ba431585d20c5290ac6c50555484e3b587bea4230ba41a88310a41f03c47dc520d916e25ba905c20103be3ee2904c3f5038d0736281811a8393072419881cca40f1cb434c8637240b1c043de520386d2404a900c7310f8147fe398876b0f8147f642588dca3f7181431b51e7a3ce052a439c97310e547e604b8470a3ef1d0c39391ef06461d628fac7430e560d5c3ac51f381ea051a4b1c98110e1213642689630ddd47c645b8870a3df181432c48b7930222da8f6c7770fd122fe42688bf0639211e45b884710e2051a8f5c14722fb0c748be886ea3d346148b351e790e625cc46d51e58e4a1d628f1c705067547863b5870c90eb1cd41894849909221d28b0c2eb22c1477e17587450eee1c32187c2e9061d0c4e1748312a3bb055c04e51618eee4582156c989122d0aae155832f0559476e0ea822690d7257443551d98ade06023e3c2eb06f21bec19d430d85d20c323e1c7c70de61f0a8ebc2eb0ee20df2628c34b068a31428eac7010c71474e1758376a3a31cbc3e24c6b87a21024320c31d22fa235a31dc747043e183432b44258c761bd43204421884a0c842104c6998d6318c3fb8c68a39f0c8419782509b9b35746e687f51b9d47363998636a3970d7c12951c9808602a28e3c41908220cea8e2c51b08c1251e47486691087210c4a351c38942470602280aaa37f25348dec96b11c946ee197841ca2b3127c02181a3015122a6023915885330a6418e88a9237325cc46144638866118a8dbc047093602aa12ac21b0cb5093e127832304a946d611186050cad46ce06280c70136026409b83f106be458a8d8c979113546be214861d006610fa8d6c61d0d1946ae1a8841ea353257449351a78852189c21f51a58852189c01c843ea347087c10e86cea3431cb4386519f806208d403e48a39086228a8cec67b0929466e49988e8a33300e4214843f03de465e4748895926622528cac5710e1922764bd889ca3270a3c05b5191816e45b68b6889ca31f15d424a518d80ae01f28c5c677051a099a8c4c0390466188c0f5518786b6108a8c2c6ef1232460e4c0896491db25e447651818ce61a328bfc31d116a45f64c488bea2f7091404d517980ba02da8b2c3f50ed645928bbc0b722eb11dc133517392f221628b8c97910f145be43d916d92f6216a449c96b112545ae18c831b080945a62c3871b0f2924f649f893ca2cf134428951658e8a173c40687e8a2c71d1c10d833aa2c30fbc1bf515f87de1ddc1bd515d8986032a8adc1f503fa00aa8acc49b0891455e1e98408a2ab088c32e51539b92198464a51518436195a8a7c521025e15526d3c73f0e82369a8a6c06f08cd2e4619f83491721) (q (ReplayFast.packedGroup 6 0x20fe41f8014907720ec00a52b18852187401992b0a2f312c48bc52f98082112293ec43124f9086e3a3821aa447205c9114c51869a31428dac747236909563a3825488cf10cc233445f8866117a8a6c43322991f963a287e497230d2c5c8437f85d60dfa1bec2eb06f91fb63a287ec8fcf1d143f344e3886a138a223c431088d1fae3a287ea81d30bbc074431185d20c4232cc7470cb145563a391548cbb1d1c32e46558e8e19528a8c74722a1195e3a386568cb71d1c32d446588661192230c43308c1184621b8610889b10c4226444b8862112a224c4310891076617681d88a431d2429052a188624be294bc4c3252d1bfe37f92a0a50310c494052ff903648ea6d3c73b1b4d22a621888a892bb13942d2495b8d6e17044ad893192ba24c297ec30102254bee4718850a5f3013424b850b0c6a113297bc4bb0929450e2b69142a53b125c94e524189724902973c29b0675257e499895ea5c7125c21884ff08994afe3e586b6a573010424b843109fe11bc22352b780920812031c06300ca0cea958c43f10af46fc34640a191aa215a04fc09f002e02828c1c72d0f7d082e18e86ef23062302101c20b0036080a94bc06b0546031a94ac41b06a20d6c089525583720cea8a1c56b0e1944be89784ad095e450a8cdc8a31101231e18e88df118d21ee4bd887aa2bf42440c7900ea213009408c49878aea06fc4c35105846e01fa7d1c43509293d06218804d08913cc688287872211327664e818f03223c8a64ecf3103163d0264cc2eb22bd30465498a9f0fee2a6a239c03708ea11cc2748595087a249e493895d11cd2626039802a930f06044b8c01f018925963ba87e892a31e3c347494b993232243fb8c9c9137466c44d493b80c200f404b437b85d60fb41bd48e585d60dea469c47708e62542459c8d51165049600b812490f3135c38647d38bea49522fbc237231901e62fb84a500f241aa1fdc9650ddd01e62fb84ad094a424c2fb8079094a42521d6c16f001e09aa115c043032a038408d41258042080203cc27f11ca17dc25884a508ee11d48488f510f1e1a3c4a4894b129e25e44bd895d10f22144469892700f206ac0df900f031e4a5203cc5f7094a12bc84b88e521220ac42518475024a164c03c85e507560da480785750bbe1f6c21087c3199104960c4818f0322403c9598fc280f317dc25284af212e0ffc84c87db07f60ff471d88e5212212b425184750b2a164c27285e50bbe15d42b980790be224ec49b8973131225c44c387d31822302c40d87c5181e1c3c3a84079894a403c1fd83fd094612c47a892bd1d9e015c71b8e3b095a11d40d4804306d20eb4092816f05e208ac06b800300f20462445c93f111523962fb84ad094a424c2fa85f7096212947d18f51095a129484984a5212a09fc2b484a5094611dc84c878907fe1a3c4a5894d129e25ec4b5895d115a23944699297037e403c252849f094611cc15f82852572442c0c4818b1d9e16947e184e50a1a4ac483c5297a57a4adc7674fa38bee129484a85f7096212947d18f51095a1294849847704fe1a3c4a4897910f212bc25284a3212e4afc0d581bf201e4a5c7e1818b24b53e8e2fb84af096212b425284a30efe127c9738f9f1f4615a497152e78efe17dc97384a5095a424a973c49f095e129415884a3212e4b9c0df92bea5eb1644979c92312054bbe4a5897b12054b9e95f81c525cd17de2fb906890cf125c977408192f6219a03fc081000201fa92bd1ad0c3a495a977c43125de168a978c50b09f64b92977c50b09f64ba2434c96b10d14bb606d816ea5d721e48cdc97911c125468d6861d12a2466c21d491b92e6246a95dc21705510de617583788bef17dc842510b80c24aea2fbd10b0bee422c3c79086a5831f6c96045f7894e17dc84452e180c200ec066809a9f3717ec2d445f7893e12a4255910b0efe128c2b492e11f2e3e643c48f9b0bee4b8e95f87db0b52168c2ec819d026e071c1f392daa5c312a4885877f25c207140df92e3093e0ac4251908d25ce423a974d2e509294b9e2b485f70fb6168c2ec874909ae149c280883308360c7c9728495086e1c348e9877ca5cb1a0c340870ca5c3442c97092e38f12422a970c4a325c24afc84752e18952423296fc38904d14b7600b802104094b6e2938832a2730d4420d512f92c644bc259912a92c712a42539138921f258c48752d984e61a3a96bc569257e484c2ef52d5827a0452969c6f50e021f12968c7db0da14b3e3b88378a59b10dc3864079827a01e2965c5750bbd23464bd88d0a59317a42c952c786020462962d1b11291496e23a925aa217442c84252b986d20eaa885d10b09563d3a958c03308794a7627f85a4a217442c83452978ad2127c0d185f724a9442e2539089221606ac23a92b1253a4a5c4a48569093e25e443c836902da17d40c4818b25714b0e44d897911554aee06680c6924725ec4915297a21606ac23a92b1253a421c4a4818f252d4ae692a8fc0a21712ac7a7910b20d12d561b48b54a3df08dc03e510b8956128c95d84a922164ae425384a3211e422c9589089211a1f6c4a4894d129e25e44b5895d1136239449391ef258317e42ef51ef8946129c84484a9211a1f6c96090871c6a11d42478485092615d4806818f0b2a139496180cb0daa005c03591ef235e113483b52c388ee0a141b48268a57f) (ReplayFast.packedGroup 6 0x1e4aa34c0d30155519e33b86b4a8cb15e42bb9460a8c71a049cd54618c5218bc386530b819e4c2aa2fd1a908fd5176427945b91da4c6aa2cd33322da45e2a2bc95f10c1515627f945388d2111aa28c21f0c1a0762a25c06101a24b9c120944aa89f17d42d1544d83564c42a25c15512755126338868c82a7056c0a9833aa68345c49a054478966230aa22c67323594b9e06292e7018d510e1aa8310a8830fac1bc543f94361994556543d85460a9419d543b8016462aa1cc157286f01840689312a86b070c0e2833aa5cf0fc49735433807e0184068917aa86303840c2542f837a50b624a81850ef20de2a15c1f70055233693288cd0ddd50a611a807ea84f0c840e554258bf6168a963c159258d508e33b8266a843130c062541f80d201ac19d53f989324fe292ac1bd24a950762b2856709de506e48988f8a8334f9424a541789a2144c27792311231505624c938aa82747142f154118932141c223540fa5ca463aa06c15902a20ceaa05c8c7123d50268b680b8a7df10cc9f751dd807a4772a03c14f06755016038833aa807038401e850302ae0452a00c51709c54ffe33d918ea7fb16ac0c293fb87da24fa9fcc63327514fde11a918ca7eb014403d51778bd2163a1b7c28b03a645da1b6c36d06de082a9f9c4a127e3011405753ef8cf64bda9f6c4b5036202e29f5c0e102264fa60f9802aa7cf044c39b811488a312bc3248450a7cb19fc9f1c67d0e194f4624e93d0a7c3044c08a8737061d4f7e10082050c620c429eec455050a4f6e32186cea7b31dfc2c753338cee074c99953d7a2861c3433f8494925f23d449753d58862126424a53d38cee23d29e8c6a50d521ebc3725391895e4e429e7d2250d9d4f3628c84e2a79708a403e4f4189323d029e1c4b527854f2601282049e8318cc7a052b7a56e0c42928c4b10c920a5c08ec45524a245e208bc11d0032045a9e3c5770e193e8e3da87a322863e8c38653c58cee230a9e1c1b101694f0626192bca77f112422384950c5218bc26c85730e194dfe020937ea77b002c22a53bb8f5e1a829dcc49908d618cc97c53b789d210f29dac04d0c6611329d9c839106e1dac3f653b187de1ddc3f653af8c0a195a9d6c8090f814c1e25b9306a63712bc98d53ab8a0e11329d4c67b274f1b643525335896e4cd29d2c87f08fd4e8e30986a4a74308dc03e92fb08794e7e2b188ff110605aa9cec67f0cfa4e6e27b85050e194e66229939708794e463119390a72f23b447053958c4610fa9c9c1e1087d4e4621f864911c24e3e4768454a71b126431786a90e5e11329c5c0410a0e4d729c4c88b131e1f429c3c72f0f814da69b49376a70b002c0595383808a029a99ec03726794e0626d80e8a6c700dc9b1537f88d6019c04c537d8c264dee23488a8a6f31f6c2ec537781b606340b553758ef60dea09ac131026a00aa9b9d17301694dc643f885f01694dbe02392e2a6db1ccc287536b8f0e1a4a9b4d2eb264d4d9e0e98266a6cb23842af88c2a6c71874993518f897e463a9b0c44726bf1ccc31c535d88de111a9adc03503e203f430984e508994d66033802aa6af1e1c347535184e64d429aac51b08bd4d4e30981eaa6a30a2c9a7885b016d4d3e44e8673051623d40098266a69b19cc0e98845908a23fa9a5c67311e94d2697d843ea5af0a2c8c892d6a68f12040545345918625229a1d33904cd4d064908590a67f018c04b533d8d1a46fc993533b918625248d65339914a23fa99bc49b008e02a299ac05123254cce14b826688af1b542ee86430a22115a998c55911fd4cbe25e806d050a032a996c1d500554cae2af816ca65318b431a870c8c831904202532789d2110297ed2fd06754c964af86b4a63f45c42af931f02d54c8e22d802aa64345c42af816f263f0044461531d8abe4bb298dc64908a94c6635a931792be23ca989c03f26254c563e486b2a627091404b531181c20602987c67311854c3602880b4a6170a84064530989761182983c051052e02da982c051016d32961468ca4a60723743ca5301897a01b406552d78ce64b3e1458268a38b1ddc1f78378a3670a3c8bc51678362497c00480b4a29f19c414786b6a25f002c05d42418482092419d4995897a01b40624987a2e62606145917892ff01444bdc28b016d251e214894692f312fc96b497380c246ca4b5c749229d25a625284c892cf12e48e2464d8e7e193221ec429087911062148440887710a421d443f885210fa289c7410a25258e3a091668ea31cec3a845158e8214523e8c73d0fa11f3639e87cc8fab1cf43ea47cf8e7a1f3a22bc42b08ad1146215845088ab10ac22a49558cbe363217bc2e505ed0bee17282fa88a710ac229493f85d64b3a46fc8df225d2446260898691bf12944b148cd91be2332446c8df111921de46f8876918325cc46048d592e62442422c8d51089229646a88a4912f235444b488391aa220a431c8d510c523d64bd88f4802b25ec00a489192f6224248ec93f1239244e49f8912910b24fc44243fb93020fea499c98112fd24b64998994907f25ac41f48f192d623c2461c979118520ee4bc883a91fb25e44aa48fb92f224b2377c9690ddd23e64b386ee88ff23ec23f48f791f211fa47ac8f708fd231647e847e918723d423f431d918a0c72460c8c3063920f6460831c802b20f400a4845908a0052420c8410029))) (q (ReplayFast.packedGroup 6 0x31aaae6c4ab0171572e02e84b10175572625584c8ab8f49d426455c5899200dcac04c058cc63012ae1c4ab1ee557063a387450d9556fe01895bd80a201f2addc0512a8156e60248112a74300cc9d054e3857e01e445894e2ab6f187430f8e5eab6b036c0c595b0ab670afca6f9178ab634fb4ad7d16f24bd56b663a8d7f0cca3632ad5c6710952230a45ec7db1179170e0d585110b8556a60d585daab4f238c9db55a58abe164aad1c559094e23d22d6c52708c1169e2d384850b59568628d9378a70b09cc14582bf115a22ac44e9173270a5232acfc0990136085c0a95469807651a2acec7cb0b81566e0d380acab330d7c128559780ba114aacac04108d625caac9d31d01fa0e3c2ca55918f1e16529bbc55f26ed563e49385949257220c495558d86d223fc4528268ab1710f4ac4c9270b21561e0aa82ff85fe044aac2c67304d5560e02b8452ab0349d421e557f802e55f60ce80aea68f00ec9a3910aaaf7130c0635469894251a2abcc4c322151aae8fa82008d471a8c24386aaaaef1b04abac2230cad55ce10b824caae315d40c1541180564a3410e833a8edf1db43b784948d37012c234941088871a6c2218636aadf0f7c3e7556d802e0084104556b851a09a2ab4c5591189559e2188497092955963b5880d0f79558e3b39264aac30ee420f555f80da12f4063555d8eba1f3aaadc71b06920e6c9255559a0f6555e3c3907eaaab019c230852f0131485e38a8147242e1d42aa9c7f52aa30f54202554f8d7e1faaaa6c3d3080936261df92789afb04848f9437b82ea0dea63bcd7d18ee31cc32f8c709afb362433286631af936266c486611b01552e25384c5249e16faaa4c3d3243f1ffc1a58751243e1012aa3d1af256246f4aa2c4772a8724142645541895654fe26494bb016d54f633d86a6aa771dac3f452c98ab24b22a9cc1b10ac6533c05a55378ad212fc24a553589521322a4cc42b293154cea5d9178aa6354b498d552f89161b52a96d4e912d154ae1fa87ecaa5317b4262552789c64f8aa76c5fb29d954963bf85a2aa4719bc3bf86a68b0316043455521833a02b2a8fc4e327c9547646189490d1d546e24695198d8617641fa87e6aa035404102551790a64b52a36d46d26214ff69fe8180aa2b124c35255138ade1692a88c069238d543e02181a3015d543627a850127c9542e2ba9509832a4c42a83cd01098d54161b395038ade06129bcc4bf26f14dce9b9884eaa03074400a53e38d561a943b693e2a9f3240c263529f8cfe19f428584fb0e19036623880d9253e3b22a72d373120152ee431890aa53f41a483594bb29f24a7c834842b008e539433980af0346065483690090abe53fe4b494fd91862402a7dc0db0abe4d3206cc0d920d153de13b94f681b33b2406c94f9a9ea41aaa7bc6730c3e1a34a648897912e254aa4cd31b0ce25262a7ac03129e74fdc4b48d018142242a06cc0d920863404a78c02f1f79340668090549c4b19cc71254ef8fb61772712c057094a3892680c05720d6129468086731c4b25a44818901120a49b447688530d1a037606e845481b33ef4017904308e246dc83580d920aa340623891b7008e41ac0678f4b1c4a388c83894e529d64ea4971844d0dba0b54167907320da14dc83a82050c920a5c2f6863b1a01036602b84a5085619cc4b489031202241447a917311da214c22a8453231a1cfc11c90550856033c7a58e211f7a45e405a85b901b153b63d785a2a9d718cc226939d0d4953a64788904a79f19ec36c82a109864a5c9e786a4a9cf13042ed54e5a0e218cc82154e392121322a05c55f11e94e7e06d939e81bb19848c640d985260a4412b801501ba0364a058512a9c30af405c94dfa2e622aa94cc1552531537614591732362536e8c994d980165232974c43325d1226e01c889b234d46260e99188a4af10a492b54d78aea073aa6ac0d32705534e471843ca9a319ec36854cf90c623fa959c1bf2565533624580c12621178602385e0a997214444894c983a607aa992d3251189531e21f88e911d6225405094c583d6530e005807ca98319cc95853a5a74a05baa5fc0cf270552f630994a0a977126c9d5c043275552e61bc8779092952de30994b58efe1aa2472c77111c952ce0ab893aa31300e48c454838ce623fc44188a5290552c68cb81eaa88b00ac082820887af09cca22429987ae0a62a57c4af27a552b6050807ca9574e5c21f533b84e64ceaa54d2e7294f070c06254a58c0a1c32a41d48302d5528e2b9857128c152863398273268a1a32a4fc0a111fd527601c86270881526e02e84b10169526647888f6a92f216c47191aea92b147c23052d5806610f403d84e525a919e633c83fa8fa715a40d187d2a8a7141ca295493a57a0fc488554918982071495e52e989764ba2a47c28f01715236339827304cd522e14594898ce6099a9fdc18527f60602a43c46d12e712f4033846312e61182a42c067086611b44b35483801e099a8c9c4b72325520624f819d015151fe147917910ba23c498d547d91c245cca3dc29722f151e619a82a8a3134e548cb9188a8ef15a428d9471092a51d63058466a8e3146c32b8466a85f50bc8ec40fba8e203eaa39c5a90b4a1cbc3b6870ca8e3002403d46c78ad2146c2fa84670d8e1762a37c77707de1f9a47cc93d11f151b61f68184a76f00dc9db546b9266) (q (ReplayFast.packedGroup 6 0x173c3f454f7846a53dab8fd17312f558862c884a7235258829dac49927695c76020846b088d5c6e11a80312d19515624b9454aa27127ca89537582fa4dd2a58d4b1087d0dbe118826f00a200c41b7807cae334edc0a35717808602ba1b7c84f22e6214444e836ea2eb0a2c8ba897aa95b52b447557158ab2511aa70c06101a255ea369c28b29c11b36369848d0d994e961b4867727495c4e070817ea65b10cc038932cae2314742ed570fa01206c4837570d8ec61e52b85c72105f15c262d984f2ae0f03dc2c49624a8871cdc0879442ae0b0e7c3448792ae070e940f282f6ae030d3c7b551e782420d248f3954cadff150408943eb87d60a9ab7ec89510815bee38e82f891bb0d2c38883890ec6101446e8792adf31c5c17b56f786a25bd6398830eade73d2c1b48f36ac7f1c5cb1f56f1848a0812b77c3f30fd55bb63fa96eb8eba1f42b74c3eb06fd53ee01a94faadcf46c48b8826904ca11f4007816eadcb1d443ca893312dd502625b940926655a5e25b9696adc752ec9f6521f8e22487ab70c7a110655b7e3d985a88dd71bac28956dd8db254f2b6dc3530e6a07ec18956d980b2016c46056d787ce107ab42c55f2d0a00244bd56d5a2fa052ab69c35706215b461ab872b061d4f7625893dcad9f1cdc0889210ad9b0fac8e956cb8f761a9ab64c00d016d269e4d3802aa4e70d744099272a8cf257ca33524d807a4932b63c7270eb124d64318934a337157c1b49685233655aab62c28b2a655b0e2f285deaa6754cc4b456c1857a0d1c15f56bf834e4fc2b5ec1d323151ee63dc870cac5b014cb1656bb80da00aab5cc1952391537e99a828f29bd5adeb57897aabfb12d4afe56b585165ace4bd94dfa9be0af2b58c70d25ca10dca9b56afa2e657cab56c4910da90eae1ff83aaaad719dcab5568b80ae5a2c4b456ab85160af2b54c65f164d5a9e1aa830ca53300fc94c567380da2424b39895f08fa1aca9aac4b926a95a5eb4b80b6ac67146cb1956a580ba4c6ab51c2a1019e557ab50c3690cee4c82b4fc55f2d094bce9798592ad3b1244015569b8542557aa7ed4fd098955ee150957aad33005c053569790c2257c35b5695804218ec23153f780624fda98cc4af2632594ab49c6b512c322944b0569180ce118ab47c6050ca95a36255805109925a2e680807ca8bb12040555307a2e64c1a23dc05728ba46321d5c78b075511e623c801108f65a141b4968991025a1e451826aad0b0da40c7816ead07127c0ce960aad030d4c186567f860a0802b3ec197256559ee11f81d5040159e606f814f023159de318862b0e19256e06280c703560a144ad567589820312b39c4bd121224044af88fb0b8216fc0d585110196119c14286430d7158a62f396288f5b13243d684ccaa2b1214a8a5671868a0beab37c4a9276e49d4a94566d85ce0f64463566b898601b4327846281bb00cc4818901120a238c476885301ba10fab34c4a90995565e2589596accf18c43159142accb26343e85663ab8e57a29eec05d22e623b49ee80b6acc3081410181d7060e1c3223fc67304f20da423f88c510fe228c0b7800f2b09469e01c91a711d2228c93f862703a609dc33991992b0a1a4417883670efe0f22b2fc4a101594d7601d849b26b9597613986730996596e977868cacb300cc21e559fa216524cacf559791da45cc02e9597016a595e28895a8acab127424986950b55594e02b8454aca31bd4287564fa2fe556a4b3c43308d2259ab26c06d2c9710cc4b356498f621a8ab23c41304860b8ab22c18927e5590e2b494ed893a53b28f9c34323e513ce0938962829b161c38d84f2828b053418c8144ac831d743e6563f868a1d42a02c06f280958f624d8446aa270674a89563b86be58dcb1cc33504a558de047835f02b958d625384a52146146c845554380a212ac03d88532a85343e17a8d0eac6715a425c85d8ac63011c226550780a212aca83807aac5f25ac2a5562d80aa22fab15c02500360462884c04922120822b14c4a7098d589e16b8420ac4b1344277562387ce583ab10c907098d587e1f381cb064a107ab0ed07107fe418297bc43325ed586e16a86e6ac33199413882c2abef0144255930d10b257dab0bc2d72b595856300820aac27340403f561180da12f42305417824e505ab07c35b083d583642989050999582e01d80a8a4870d6c921841eac13483417d5607a3620992b02c4970899580e01c9394969b0e145a656018962565aaffc4ab098d57f60d8930ca6e71eec3dc86369ed71c543a84cc18b9e0fd43f54cad995a3d8430e8f6a995b188c30f8f8a9793127c0d380ae978f4ca45e2c04d08990e365e3838d178a0e0c5e4438d978e0e1c1c68cac995701449b9807c984f06c41b48c26839b0ba417781cc978f2f1c6558399196d32d6afe8cc9196a0e0c66055fdabfa32dc1c78cacabfb0e241cd8caaabf716cca0b534980664d24afb55db821e576aafcd275098d57de019807aabeb12ac05b55f392021322af8c8e1087957be48084caa2cf45c48b984b522cd57b643f8906abd708cc17a81f0abd3187421f55e78dae54f2af2d19703e1578e8d792fb23195786099802aabbf193c233528988524a22aeec7470e8a1b52aedc73706255766098802a8167014405955d78eba55743ca89331315575642586eeaba716c44b155d1a4c224daae7c2b7041e) (ReplayFast.packedGroup 6 0x60ee24f80aab073158c01d892310f660e47e491590226046484e818909ca179c2c85839a76e036c84e816b093e0624b055837819a1304a4894a7304560d612a8b7e9b93088c6e48037191e199421f5111a22260ce0d080a6b063198c5bf582f83e600ac24180aab05b025c0a991e985d20bb437c87090c6e081a02fc05f23d160ae4b49275a4ea580ac14c00108a5609e32497d4b04b0cbc0e55823848e08fc19d58218ce65e92c0fc19703096076095833ab0370c04adc538f8c9212944b49663120200049c757d182625f42c0cc2853011605ec038968b02b00dc21f581380c210cc066803b251a521a9b3c67304ee4d9ac04c61d0ce609ccc04800510ad60464af97d4aa8b469401c862704fa46f4aa28856b01f19c442b580d8abe602e0c7847eb0130f5c962948cb00f4bbc1eb57d58cee5f52c02c5d710655f9e01f82472fcd600e0128200b0030714bffc2a526015fe621981bf01c25fe498057fd87e60f9441957b7897a5edabfdd27f230125c626081bf12e2061abfcc02b050a0744a46518184e64602bfbc66105795fd633994c92fe7225c34857f1851a1adabf7c6712a395f66bec85fb0f3e1eac91f9512aafb127cabe57e584fa19ccbf257ed8bea127c2b481a70b495b0e338890312ae59a435b87c92d855f96bf297d6afd7127cbf4c19d0ade16aabf3c30104015f969629366afc71f2c6b057e181c2065408a57df81c2065cadc57dd833a5f6e2b78182afb3127c0ce97cb8bf65f2abc2c5752f095f5e313827d0d195f5614686b4afa70f9c20d57d187da05ec0e5559f80c2033401d959eaf9f0654b89575d893e5d72be6d7cb0f56450abe5c5a90b4e14048a157c980c200fc94657c7853a03241f382dea85707fca1553c980324f22be2c2e905da0822be1c2430602080a9e5c04f27964b72be0c5d308cd529e03494a6af7f007c0c357bd890a124c35357bb80d64b9abdcc29d01915ede3a3874900da119ab2ac49d0d465954354558989d256249db408d811a027abdac55f0ab23afabd9d3b725d64dda8a5c4a9094e452abd8c5e70bda3c7abd7c7bb0d455eb676c85ed1da15eae7e093b7210d147625484a5211905462e785d70a9d037e03481c30a3a037c0a8813aabb317b4856544b8bce17b4853493b8c46074ca58414f811a0344aaf829d0536265425e843300c200f40a7893b251a0554a25977d12e71d1c233408d81a2557c14e8995097a5384030824912e6023423184610dfe04dc8b1497384920344aaf829d0536265425e843329c2018494689732efa119c3a3863b2bb1508e0e99422a7af12749eb57a9893a1a8424985a2aec71204bb157a7895e560a06ec4a500ae0372bd2c5631185511e2ac8677288d5e8e02b931aaf0f090cbc357a1a86e056cbcf50378abe156481b579f8982018406894a8af3b0ba417583c8af370bbc1758184af3312a47e55797818a06e497357958bd6131aa26c19728994f1e2bc93c6af2710f4bc8d27509995e3e24284930d515e36481962892172294485578b8a321c32bc4c01d00520802bc3c2fd04055e160708186af07120424686a8af031cd4187577f8de61c0431e577d8e9204dc19d577b878605d41e557798f6254eabbbc3512dad5dd63119754aee70b7416f835904a14afe25992beabb30184120808d2bb15dc6396863c829f053c49d576f887e5db693a9628aed7184c3bf86a2aed30c1410146af88ee1abaa58c03929615a860c796a0abd700d4af555cf868e573aa9cc4b52a714da601b9368a7d701249f552d784e64b5a9a7c273269d5c1e3919706ae0b1c64b825409852e50228cdc271233523763ff88dcaaff127cabf5217869e485a6bec3431af955263889548aaab11b4aaa5569894e55a2bb3c4a92a514e4601c9390a8e312e4a3846c789721b1ab81c7192e0511e60098478a98309cca605587807a561aab0c3512ac14c9e01b9326adf312840555679807a59e2b76c3452df159ee01f967aace30f54b7655df8e2e59c2acdc4bb2bbd4d1e0669346aac7127cacd545387b6558aa00c57128014c2e261930a8fa7127c3e9404b8096514a98ec18d2639215e42b843eaecb13040e283f30195543e24f950ead7f127cb5f56cf87725b3ab7bc3bb2ded58f6023963cac63126cb1855db86aa576a6c4c7311b115d8e24686a684d719dc1355761a2de05c2badd75b09915b2e24e96caaebf20ec427807ca56f4adc101575d8ade4bdabadd275087d500e0cc9402aeb304ac0e7575791465612baac43f2ea749d4a9a57518b061a2a927d5a329f11abe2ac85e70d5e58a492785c0ae9f20fc42e574d8bd2567217fc15905fd5d2e39a8636a47348e436556f1807e5bc2ba4c60522a1477623691dcacff0124b3f57478efe1a4aba2c49b23814ad60cc92b4ae8711ac97c57418466079ab29c4a52ca5513e2b4944ea8ff0174a3f517b807e45eab9fc15301395cf63248946930f261c480543ba876464ab9dc4b90929536648091731206227414594d912f55ce6449889eac5b58b446b8404ae6f4d2c4815735820600aab99c495259b10d49665731846e52b48d7542f80320074a1752d5832a038496a54b58b2619bca5a572f819e55eab96c475098d5cae0ca92b2acb7596c4b454f7806253dab94c03104625a2ab93c28d29920af444988aeae4b01b44b357238856156425688c2ae43)))) (q (q (ReplayFast.packedGroup 6 0x1f44ae885ee925312a4494589d86a20ceac4dc53308cd52c631194b0a6d3157c9b4589989ca5272bd2c4b32f4955ae1b4956ab123003c9a1492bb12224ac9bb49298ce21ad2349c9290d25625e9db89273121625601988d2b12709bc86b58918abe13a40c68590b11f0a1444d588d84ee215a4a1c9430cd1622e339827324ad62262539874b10f58a4c42d4471201620e3a487450bb9620613f878f0d2561fe0009498b0fb0a3433b81d3268561ee324828d0cee4c92c3cc5ed099961de3c7818f0b2561d6b9b9628b0e75cdc2645871a8860c4439885a6b0df4bbc349586d8abe11fac35c3e5083953063a18552986b0f9415441c3986a070ca605869846a5322a60d4c120b5619e21f9865a37e1a42a60d4c11d9d617e1ff9098a983530484a55b983420c14b3f80252b71616618281a1008a045c08d813d004a01fc114967eafdf20b4210533b885219cc99d52d984fe1e3cbf7528b87d21faa326c4f930b1070e61a864d03864a2c2549062a5174b6432698611d8d070e96c864d30be00cc0e188d320bd070ec2f84c325b219340e1928b00da4104c17c51b08ce190c94456b1850a1b32945d05920821eae8d291bd120a25a2333c79f0f565ac20e1d85f25b219340229865086601b4946867330025edc03684c30a3660bc233905d235e187495886430ca623a413c927f1086415434586670efe1e1c3a590650fb617e42ee883303864a2ac32d85f25b219349c79058b0c723848d758618066598ac2fc64d1d8d58763bc837ca5b3193483049418ca6119a469c4a72cc5193696c864c8cd7062c976464d8c9a413c93a9535215219ac845806d09921334b0e84a7213a2504851466bb056413a326c8d30cd6427406e908b0c9a54d4b1490a9214613344a0d801097a01b47258e4f0bca17b4855851b0fb6119cacd85dd0bb2194c0d581c3037e15c42b9833b202a1c343ab97b31f920564284854e8c9b037401989031212241447188b112be210c4299659087e4edc7e484e50c2660b483889410c99037625280dcb0b3038ca00466b91a66164036866b2a6a5874854585b83461692b0ec49f0992129c36390a28cd75afc83880331206242447188b112be10fc335894189520a34bea82712fed19ae019890311c610fcb2c890510a6242442188b1089e5afc326d0711c9239341388033046e185403f807d05860af4029805507a20d24b0e88c7128225dc32697010cd56166b5f908b00f2037606e84c8b0af190cc2d54c3b0b22142a0ed4c303cd3ed67008dff283a3ed2ba9c4a91b9555a60eb8610a5b3530446952b388ce190c4a346c788661b1a41ec67325b119e6138918a86d720f4132826706d619e2469ced511a6551476248d39daa234c76895691dae5d4c9599534aff35cac75a55a1808a60ca959d3b71d5219c421489031202612c75a81952566568c76955699da2011476a84290ce609ccc2a8ea907ae252493f917123622424ab48ed32b423b2476a82730ce6132403c806d2ff23ad492b80032d3d56860d093f1090a132426684a50bca5eb4ad08ecc92bb179c76948d39daa5afc764827f093e601cc2b8ea90346132426684a70bca3b4c469856912b9615e76a867330ae3b22c2ec06d30b7146c233541b89a2506cb12585991c6580ac2bc27f30ab00dc92b585384fe61463c7984f8ce21a3ac26c06d305f10ccc17583d893e068c2d5582d808a60b2c17c49f0d8f1b1ca9b582d83420c14c04c11b004a0822077c0ef107550c60ca9430a71f00cc2529662986b30d470f8e4f307a602472b4c35986a4e3c82d581982a6025a9c7d819271d60261469808aff75fec474489b91364d9ac0dd823305905560aa981aa71f30d484a518984de462261acc35303260bc9c79040b097157cad5582f807603348d280390c4e23a4451982f20c619c442b8281014e02ac82a8481093e066c0d092bd20ba61268038fbb306f06acbd9582faaf259e61429366a71f604c61a981920b21294b3c938f20c559e630e8e1d0076033403084390852130c9e09297292660b4c1198370ce604c40dc905f305e401cbd288e12bd210ec01b84e52cf23eeaa3cc33128f1611e474927f0d2561168d8948cb08703a43838636b08357e48d25819b03200ec066945d221560fe2b193a4b07b6064abc58398c4e603a072c0e5005560d601c862704fa215ac13c2e905da081aa48c0cd1b91372e01b9662986b604c61a4dc9807660ea61ac0cd186a23a447091bd112a257c8b888ed120a418484584a5098a372485185e7213a127c8ac960b1f9206240ce90150ac6036c0b581ab0b664f0422890a89b93422c725803b019a018426094912216372404b8229306e413c01c862304de53226e4ce4b02a60a8cc1390a8986b033403084291b924af49e080c3094613043708285211642a485186493072095410b8c35055219dc1f993250b76372a92ac4c925560af26e4c0cd2116129492a90a90dc219246e490a3306a60e6b01904f00760334030842925c2025ca5985450a7e3f249db909d093e5afca89960b20e240540c4856301b64e926e4d08b215219243709603209e392c01d80cd00c21304a4898372216567c04b94b30a923f246e482a8a4ab422cb01904f094a392c0d5803b019a018421c84c3252e524cc168153048e60dcc119255214604c480a982f3072240c26285e7213a) (q (ReplayFast.packedGroup 6 0x13ac30a87650b6e017aa54c4c12951539e2ba81bf29cd526636e9498a803039ca005525892e4a8402696050c2618b434591432a4953863bf8596a94f17ec3d7849d2f52543435047b9893a1ee2a4cc7af0d45519e06582c7018951260e993672b0a0a141b397bf019507be06d8369107e227c0f7543384ea50caa1cd43924b202347675439811a11ec77d543781c2607aa19c36903dd50be02b84af293111ee018823508f54ef602b931b272e46ba973c7873189496602b9390a223003c1364e63893e52042b7819d285d25662af907d12b20322708c27700ae19c430f931b24b21a324acc1bf20150236708943308de0232068c671095e1ad44ab8959113a23c49de9488811b02347088245007e50dc06898eb311e4702708d4e11c22395c70897b71c6a398c0688e110e8e19242378b5ea04b2524a244e639c2202360468e2c9c23398c70894e1011a4202708ce1100c2409486fc43100824a32812c08d1c513996b5089009c2338440468e632089384601d80d11c22521c731808d20ed38467088e6381a246da708d469011a41fc324844f28d2109401d806101a2187cc9d806101a2538414d829d0cb6054c6df82c9012d3816a3389089c07240ca9a4ce38cee5a4ca114b79800254c24a1ca2f03c628fa135ccaf1886078c67141ef83a609aa0adc56303160da40e9867704ea5a24976414f85ea07ba046c08d287253840a79051007202340a7803d28d20344a708e050452056c30e91a511d22254124c2772991056e0e994b104ea44420a7c08d007a053ca34843900c253845bc8425326e380c0ad8e670491056e37f8e63251a18740ad42499c062de4c9b80d1011a45640a78e0504520924bcf84290c3a432c86290cd0c92511c4a14e05b1da0232701cb79326e03440469159029e018425498ed0452092470184c1294e63a470280011c2e4b9c7088e651cd2157ca4c4e03a09612a470145838b0610ea701d047209a380c2ac987e96f351a48279469011a053ca7098ed007208a4c57415b8c922b82046c15b29c203440468b7928d2437c7ee90250ce66152812c03b04f2029c05590bb0902127c0cd92bd21b260dc812573da88e23825bcc08d16f2056c8244b79811a2de40ad97531f71056e01d806101a24704a1994370902121494797a101a24704240910b053650dc95e812b2926018401d928f048a5354a348439039605cc0cd98a302b6606c37883110c6e080a702c03b00c20344114824901564a3c30e92e7128e19247324e038c3a5cf48234b79811a51a40688b791fb6381470191c1286e623e240910b29260a6c0a94b7980760234a34806101a22de4a6a91c1286650dc2408485093e4a3cc4797a1af421514952588f831200dcc9c4b79a8d2413a046cb79011a51a4a7090a8811b02345bccb79311e442a5bcc03b01a25172046c03b28d20344a70993d05360a74046865b3262076c21c8425225a19243118b78b27f1304a53408d80c210ccbdb808d251a054ac9ec03b00c20344c9dd45d018d64e6851909d0bce13a42ac958ab07300e4c1c59378072189c338988cb26b1bf431e5933886e120c24886a72ee21a92c98c0392ee964beb6587af083d4c962ab9324b25b2404b34408d81a211b4046592bad4e027aaf2d6030c465792c94c12b27c148f637b923cb24f1d242a759258b321aa2c91ce4b1c9e0ceac90d7812dea1a8ac8fc95f0d6562be827862321525cf484547b98f7662ba3d3c7a70f71478e37d91e2b23b6424835591b860a0f02c04c305301164666c68d870cc631d2c04c0493011645ea6b818497d32ed45f4866317d503fe12292dd04064c4c17880feb22b13d427159138ad24902c88c243047a0ceac04c43f087a184c2729808b21f10fc21e861309ca5952c86c4a5098d5046a088221067501de0f3800900ee03e2c85cb3105ae330abd8c06708da02743ac85549e375ec478b85eb1e35642683a85eb20dd641e23a84770759641643b8146b2071e2c9645901892616aa7d6c4a91f5963fe30993a8b1fb1e2c2cb5527aa2a549ac7dc1572fbd5e46bc8843eb1f31eec24e86a8ab3b12dc2b181b12b3963de3dd9654a3bb019c8ee58f5b1d60b7417183e5238e583ab58c6432d6163ce1f486d0a9df0bbca7758f1832e4c42c77c41705c563b606894b2b1d70ba41768200b1d313040df80c4b1cf226c828589d85d26272c72c5f926f15da602483052ed259fc01281d7239a046ac71d2610fa163861b49585001e05a2c6fc41705b56376095815cb1b715ec24a58d98ce2495ac6bc789309d63564af89092a69634e3139866b1a312d446158cf8f0e613ac66d1f5040d632e8d48594b193019c2325365a6ca4edac63c5ed312d03fe09e80feb18b19c434558c38e8a1b32c60c5590b1d62fe012801b0235611e3139847234962f63a18745106d62ee1b3817eb17319c495858b78956598ac5ac6710b0359a42c095aa8d771f2435d5581ab021322a69c4e529a502ce14280b2b167189c34846bb8c861aea91fc501247d62c639e873f0d6562be2b7819f0b515f7e18297de9d0f5edc74358ad86d25b9ac55c21724f562a61788202b14f19c48d6559189d21564ac840ef87c60ecc49f407b81de01ea963c049258d629611b847ab14710dc0eb802aa9df0ba408c46758bf253ba2b0c6750ac2230ac50c2230cb5627e396863eaba3) (ReplayFast.packedGroup 6 0x140c1588b3f29de013c8db85e11c2e066c0d0953f01aa01b428181d31bb638c47058df5005e08c421580db2ebd54fe59f85e10342066c28194ef009e391403081d31c6237bc7058df50856260406d80352e9d532e1378e169c9708dcb454b41a4da460259fd4ef0a06388c59f8b411c2e09ecb86977529de013c28182310062532c03e4b419c3a19cc7254b3f9c46140c1588329063e106ca77804f2a7e385c70e8e4b2f1a596c718806d1bde03542558def05620cac19482e9054e4b5c1458b4107062cfab2dc27f008e0ac4195831f05da0ba4b2d861304a6081a70ec0471c395e3628184312f9237bc72296c51c6154fea7785032a7e5dd66ed8e4500c25d4e71896c51bdd54fea9f94eeae1b53bcb868ddb2a7f00c4a9f570d8c2611bc454553f8a0608c4b45968d1c6201b46f754ef8862011c94654d78a0e58f2729c4170f89053e0e98035029d391601d93589c7f5abc986432d86520cb417582ef02fe535cbcd4e1d85da0ba431982088e0b011ca2a4503ae1a3874195832d1bde12ac2818e4b28d2376c02887051c5210c4023928d00e654fc6ed832b063e0bac14282971ca64fe433d86d90976385c12886cf046a116c62c8259187d1c16b868def1c3a140c72594691bb6014425084ab1c7e37d4021950f250606540d08e0b2d5e1c1437c80b7016a0a1414b81b11ca6391433d86d92a7a12fc96887c09c7f3874b8685031c9651a46ed80331bde014425084ab06520c7c72c8e3f29de02dc14282971ca619ec36c93a92a7a184cc97843f05b623ac11480a12b7953be25596ae9cb312ac5aad5c7276d140e6f784ab1cb238a428198611bb5140e343870505d60ba417780d300765d4c0ab850329de60cc0898e3f23a2388c0ca878f16aa382aba9ce291b9637d272cc431008e4a346f7832b065a5cf403984691152184cb1e84e5008e515471f8431251a013c33985e10312396434584ab1292253c8b991a9016a165c2ca81ab0bca179c2ab92411c89396617582e90efe1e3c3c38e231cb2105c1e1573d81a646dab86ce1d2e7a02346ed970d1c5200cc17682ef019e55ec729805f1c6210cc01580452eea385ab9ece1d00da38c42528017011a376cb868e290066033cb7c96631c955c360468ddb019e011cba296f91c2e53dc72556a1893a4fba9acc2ed05de10cc9ac5689833a5a22281c50329dd25c62ba8970a1bf018486f54ef807a055ca7756938e3a5c32b44c56f2f3559660d387bb2f3958ae08a8355023554661df8202a8cf12749f187b50d45516ec4d8462a8730034ad5424380da12f4bdb823d048650d4a3354138c16195a9c8c7350e1938661fa930099a312a4c3048ef8a3254622bfd1c72765017e046842b00be033c8ac804330665be42bf8ecf1da23b2476a82790f1e613c4a4944730965fe4769457f819e46dc02f8043019e5be48ac84af0856113c0468e1908e2334483f909d2f4619dc47788f111c623d448296590afe1312668c043019e60cc8ac808d0ce25a4c668939128261e3cc27868b050218748224cd1819e010cc19844f0d5a221c32493bd19a209e48335413a0ce64dc8215391819e45649c8842b129249fcc2589092c52504cb959005326e402aa09d04d326e41f29c8d07b326e412a70cc05f0086033cb7c983322b212bc2158e19212241ac84a94bf03120654c36900ea4ef5034b1552598c664eaa70cd43920913856c2589009c23238cc044939b1b2629c000945b1291221e12a968f0c760812422c7710f811596c8f88f2852b122c2d541ef8c6612649d541b7808660ca02fc4af08560234067805f036e07bc76a8ea90cee128405691b71d960a54ab1819b1da24d9475a42959d8a3aa40e98ec905ea09d493b41ef836e017c06780570aca07bc8db93911f7d07beb44805f036e15940188057019e12bc21591b7110e41fc250867703a602ac056801703de558c0cd907b2016036c2af884483df033c8db867720ce09d414a81ef20f663a4a17907c910f06dc02f92590acb033c257842b1f72413c33b84a1015602b48db8017031241142b2900501b64d948259563208660fc82684c10c92031c14293188acb0674c74904b209a5cf49db41b780be033c04681b71d8a09dc8db98391d9506de708968900be033c7dc81b7236e411214ad1b7093e558c056819d03df419c0f7900a836f033c21580b1036e412c9db88e911c249fc47695ab3096511cbd38557200a413428884c1282624420dbc49f2ac602b482182790afa00bcc0786250c2e385470c84af085606240ce900501b611fcc1f85650ace0fec4438939036e252448098d70bde13120dbc36922e246c447696e731c25e9c14a8127036d50bead1978ca72f106441c405fad12033c04691c323825d14240849f00be3efc7e48959a77a3aa202fc05f213a41fc9cb8ed480bf10acb4989591d9637746ec861d00be4edc47488e124fe62d24acc67108564ef432497a3263223bca1782852b462562b49ced1277a41eaa09c19b282641bc3c78279309d5a26b4480cf209246dca1c41ef83a607bab44c0cf011a470cba290791d9e4ef484a5397a76e4e5cbd15413833606fca098970aa33039cc8a52e386aa61c2359c5df0a46178a2dbc04d25c5114624685f50a2e546202fc6770c9200dc257842b1206242448088e3295e257c476843d087e134c359931b08a2))) (q (ReplayFast.packedGroup 6 0x473c1704c8d9b4a323432f8c8e9b4b19943318dbe990336943318c80b2db65ac827862320fd4ef684490a3214a41f49de8ed2b2d7187430f9044b2d306846e65967a3a60de40708579285965961978321049532ae0d88caab2c70144b98c0332e614c6633b9318b2c30eb44a948978492225c8c054198862528ca0c54b98aea5424a1881c12f4e52e2cafc0332f216576a4d94bb32195cce3d186950f6a5ccacadc67b097e4f52cacc1890bc1545e4719516b2af1264b8e592da7a6240aad5d5ab32595726a7495c8b14f15d4920589bae6e25a2bbad2e52ee95d2624993dcae2f09dc99954c38a02513a04fc09f013601940a94dcd89425c5a683d4c32b7933a6399850f0e0e47323cdc21731351e5e3cb86e90f35102e17483530675101e1f381ce862f102c18b840699c32044c574cdf8bd241b264ac3a50726341a610c7f91929306660c8cdf183616f46744c1999c230642d88c2099c316cc2da8ce09a170e141cf83971a15357e6af8dcd314e35829bfc06708d601049bf809b0a525d24c64595581aa470ab05c0cd2c15654e020846b00ce02726afc7c91abd355e3fc8d56b0fb1284c3e5693871e5a4aca8c3492a99521e1779486b26710c4c9948dd879e2372ca7c1950bc152be21594aea29f12dc8a756bd84de5af2308c62b0c215e7e1ae979ea8db0384a36579b8e465e6aacac4a12f7d23be2bb88eea1bf437caca58278dba592271cc38d1c71538e34394e292b712cc4ad4457897e115a1b6c2e706d951de25c9476ae4f09bcb935673896659ca07dc02f01f55986c139660a9d71264a75544580925112a39c49328e524ee11a893ab29b1dcc24a55b181b60634ad8594b91560af2ca4c49b0095199e28b8666b28f0a5cafa524d88da4932a72c4ab00a25394263411d80ba1f6c25f86d10d960a14321811cae3f572402884ab2e3e240245ec4bf117945d6000800522e96046324896930222422ca2ce31019a470aca1c4ab24eb49d42645941807264f63119790b27700c4118807cb27310fc49385928c23075c3278610b25f033c0e155bf846256fac8fc4ab30c164562348f40a60f54d49838900a79f55ec03693cea72700cc42991bd272656f2a88d57b252e544231cc7070c714c66324828d263163b691c82a6b1c31b2c91c8964b1af18b49cd548f896e523a2c1c61d0ce210a493688e311ea160cc6258b58956598c0009540ad4b1b2c1555317ad4a4c5c35a5657890a1204ae596572c011ad63248671095e1ad2c57c6c507e61f9a902c72d240a18fa95dc2c92575357e6e698a71abd0abe1f882aeb14f1fe4c534d5f8fe2357ac53c7ff1ba1626e1f8977cb11f1fcc6aa4d578fe21fdc6ab587f858a0d64c355573859255ca8b7c1b126ee45bca4d46c98d92088ca09587d833a011c0574f9b8f5e3e6ac38c5190af56156290854eab230644ac8407b805e01ea9ecd6310d4213949ec5837a8c222a2a53c4ff294e18bc314914329d960ce25f86d50d9e1f6c373581f8c0a4e6a9dfc431002e4efab9dc57508665ceac0dc06131d1603e9ce93d4aff3066c48851c983424722a52c5710ae6124c25f87db0dae579c35286cb0f525292978d2f12ee95f962fc8420af7f1ec4af357a9ae864d7cb8e57a783364fc2306c21f0c1a1962bd0c26f30f95e7e41491b8af3b06ac28885dd0b6641babcdc34301ea0beabc6d7630da14e060248305041104b6095812d0189184633e86108b5b14f42d64173826205cc083938096a309645a857758862125ca9b575fa32652ec26645cb818e0fc406245c58b96171424a40e5807e08141a9982300c60392ba9c49d0f5e579a960c0d5236d30b66ba8c2d0b6a364226fc4bf258104ce26f813301d15b7e2fd96de875b220c45283ac9cf70e3473d552daa5a594ab86c7bd07855aee03684bd08c505ae43d816aad6f190cbea5423a2da508ab2dc4ab260954fe25f92d085db0bb417480450401532ea9a94bb26694b0e02896b685df0bb417784332d75462e33d849d2a6d397612680969c6302340e14e2990f65a7a711c2330579385e1378c3e9bd30cac18f82ed1c61378e027919e9bc301446edc0b71baf217459fc853233d01de0058076962f462c1468503a5860af21c6c38d1c8a140c58b975296675abc4c04b1780760184066928f01551c2614597e4871b2c5c1c6831f0656140c158953f04962cfc38486f90e160ba46ed8de11bc609bc5898b2b03c62cdc31f96f92cb2010c6f48dd70a1e13a45994ddb871a0c7c1958503056254fc1258e231c2d2c5e1c6831f0656140c158953f0496376c58b8e5d1c4708c41378b12962f140ca9f838d1bb60c7c19582b104960bac1748e231c2e08c458b83831631388e281953f071a376c1588329063e106c195824b1c462c6a1c6c50305620354a9f838d1c2e2cfca9f8503299608c413782ed05de38a4015806d167e0c7c1958503056254fc1258471187d38a618f832b0a060ac4a9f824b167e38a4a65cde12312378a714d4cb1422388e1188e16871b140c15880d51c5254fc194831f05d60ba4051965b0836388c70b827b0719596e194831f05d60ba41e083c90f62108a714c50305622cfc714553f8a060ac46fac32b063e0bb417480451be938a60e18e289c630ba46fac25304012cfe28182b106560c7c17682e929de126c0238b3f238208040428252967f) (q (ReplayFast.packedGroup 6 0x2dde35397bd2a3d2c461f38b1093132ca44c4873516ed2e062ee8ba120dd2dfe6d883951a752df65d9866317bd2db62239281090212149154b5389c61df43864b4988621a6431b4989965226240849382967b1d141f4989c93132ca420592dd06aa26248bd815c93130d540ae835506221bc459e8b2913120ba401f96f103aa62748e383e917012cf64c4840b05b92c9621986589313262420582cd167a60c45924b3d87ca1d1c111989c931326241668b84931305ec5a9898916792c4659c81c6960b1814110845b0cb1262612c8b4888b304240ae440b96520b440fd82d316f607e622c817b058a2ca40f9823d03f2091416882d30c26510c1aa815d020604245be89892abe2d842a285331622102c59c8745038e2c12588c3e707d22c165bf8b05167a2dd45b68b1116a60e461c8979c96ff10cc32f932316fd2e0e25d86d109264f34972498986aa057408182c505a60ba4238895522c6095410d83e9086e1a0436884c3131125564aa8d8696fb09141aa815d0212040c11e81f303f210c45e2844b08d2120424285450056061403997c70192102c95381ca96c749f40ae445996522d8c5be861306aa0b2c16b809125ba2c8c593815d0e8e042410c82210c1a18ecc4e845907d21b4424393f0964f2c9c5794b7d96522df400d80492fa12df65948613040a07545b18b7d2c1e0ccc1f483e531ea4e0c0849243170311b4306946901561b7c24084870da92df659482e9238e1bc45bbd27927052d8e30995ad05ae2d8a5b5c7f119152d8e5b1866516392d7e5d9866517c12cc618886f701d12ca61aa830f0dea1bc4b538109021a5bdcb68978102f60ba4594989d238e0fa45988b5f16d6196421994510432116c5c195ac96d72c8c16b8b7716d635045ff8dc11b8637141c887f120e92dae5b58b7c96ef2ddc83a8b810cc25aa25c0cb810cca32443f88c9296bf0d5418786f52d4e5b44bc082d305a209445c580951afe25545af4b3186aa2cc41698251012a334a5c5c35504a2021c32c843317512cc6b53810906aa0c3c37a810d2da25e045c5865908662cc4ad6845b1753514410c4b3188660b5ca28821908b62cc2594c3552d4e0424081810d2da25e04594821504422e2e5918b8385ae029a5bbcb7707260ea45d7866517ad2dde5bb8391177e19946064b779a8a198462f4b6b8cc62c8259cd91702fd088610f82209653120c0574b278cca289a0bdc35507c605ec5b5830e964732348a98dc68f8f0d541748433280a0862221c58d0b162ada110c225043105ee1f1835505d21f1cb07841b17522ddc9ba893f238a0de48e986fb0de61c043ad91e302f66444188810d265a08845fa802300c608942219734962716342c58b688887510c2fc85af06aa0c4407582b10fde2ff416b88290dba4adc31b84391646110c06c8b2716522c4c5e08bb51772313c5d64b1387522c4a593cb2717062ce45f48c0717f21c6c1a6814d24661d4259cc3a916712c9e3318b8b164e2fac6078bfb17a6313e0a683df31c62432593c3a916792c8e5918b5f0cc62f8467e8d951ad635dc66a8d930b160f7c358871b32cd2c8e5938b23189e31bc5d98c7918f630fc63683df0d62162438899678752575a5fec5f9105e14d42ec848127e12fd6110835507c60de48f1841b17522ddc8e9817b0de60c44086932d05d21becc8887790e024714b0787c70432089c2448bf50da219525fac6db2d1e4ada5f7c5f9105d08861aa83e306f2478c379831105d2106c37d99110ef21c0449f87c704420b3495b82190862120c5f6c6a70c6d2ea65b5927896ef2ddc1f18ba92622474a5d4c48b091e659a5d1c3e306f12e865d08ba317de16f45fe4ba38b6a16cc5fa4ba197462e842d88ba896ef0d541f1831116d71bcc1bc4b01960e2c0c2c38b00960f2c1c5b5858916ed2f3e3c7819109d22fb25e6cbcf17a2161c5e657d186aa0c440ae87352de15cd61f187c7039e5f4420d806b011a00ac024815c8f8f07543e3555da8565e0210cc10d2e69085610c8214a8d71d8c1ed955d131609cca3542af842e02fc15750df819a437acd3c96929d25802cd2d9872c054d062af925f0bce4d02b7ec1d32dfa5322cd1d76d276d668636282a8b33f1a0c24a599d89ca4d72964c7872591666e0e180d4b3331744365599788be118430282250e1a4ebc2bc868325ed665623480d8b32700c411a8caab2cf1214cb35991a2e6230c05a85572b51572602e95c92635494602e9250b0b712c4b00811d0a22124c9bc450d8a1a616acc7c4ab29b2132acc6c67b093e06742b786d9250a4fec353598b913a4d2c14680132919662601d80cd01555a5e14b9696b30f12ac47091bd22e623b4482949b2c0216cc2635985920225a2cc1c8c529fa230c93f88e10d16161c21d4215842a00aacc0c609005565fe3b987e4a77f12e44b38469277e01c4a099354b2fb0c14b3d597b8852511a8cec4c3233948260379208b2f341049f99060826347b41fa81c9039e25940988184a83b167c1de87c283e300c445688af1122214ca0e41e983e200140f45977b2ea42cc11b8ee4b2eb08cc11a8ef2ab97572c8b68264a62f0a5c98b5973a16e0da480e51d58de64752cb8c60903b165be38387010af561a60189868b1b70da480558d3a0e20da480a51cf887265b26d2c03931a5183e01481d90e0e1c0430798da991f) (ReplayFast.packedGroup 6 0x2fcc38f8b9a96fb1c4c3328bb517322efc5cd8bb68c0f043407585e1170e0c2c9f9860716fa47ec5af4b7d96fa2f82303d4430bc21514299882f17422e7431b91fb015e181c24086d50dc12e766008ba517ce300c5e08bf10e222e6e2c39416970f510c1aa978117ce300c5dd8b5f32ee15145e94b7b82ae2d961aa9443012a2f644aa85e100360f9c5eb8b3d03f25a9c188815d008a4fcc37a872b0e6a4d1c5b280a72c6e56b458197ef290a2f045fd8be5179e16d482a8b9d17360acc5cc4b65808a2cee04880a695ff4fc4b534955821206a204acbd907ce05ec04a84870926060c0c392790212006439a96a716124f2204acbd907ce2f5c59e81f902f6510c4aa84850306061c6c492790212116437a872b0e6a0254b5340a58726575a04ac481003e032c0738019033a128405293c9012a2bfc2108481167641c45ed854b12d630245cf4aff894249f457f8b650f1e301259dc82d2aaa2c4e10d830e95ff108457f882d170e2dec3448b3a95ff301c417495597b20f9c5eb8b3d03f2510c4aa8d8924f2042422c84210dea1cac39a96a7007e2c4c4178aff16122f743549071180f41b43438c070dc241bc25f92ca980f1a1c82a906b0dc2179cabc998f1e952f7657f927d180e629c98086a9180a30243c78c0f182a2f7413f8f510bce339a60acbfd1f76415c2748d9c981f417c3c7930117ba09fc7998f8909d23372604d3011eae2f748304b9fa2923e9c5cf90fe980b301483d4c07807e2c0c04880aa97fb179c82d4bdd84e20a2c6508ca70b0e328a5cfc2710516305c65485b519452c4e0fc895508b20424b5392790e6a00fc3958421105a1514ad68b09ac6e02aa581c65918ed2bfe2b785a292ab07e44aa97ef16260d540bd8bd907ce5c4c18887350e56006c59e8bdd15fe58dc5f28bc10b6a2e7a57fcb0315fe16d45844bcf97fa2f3c602d09d212241747a98bff851662d25e7c5e71f862f3c84a4bfda0f6179c83c4bdd962605ec5ec83e703065c4ca21856f244e55c400d8bfa96bf2d7c5ee4bfb8f8e426a5e9c58717832fec5fb866517712c4e0bd8bd907ce0d54b89815d06aa5c4c1888735012a2f024aacbd702f62f641f38183091605fc00f83552e260c4439a872b0dea489c59e81f90da2108441785450a5e255200dcbd907ce2f5c59e81f902f60d540c48b13084220b4415801b2e2605fc0c183110a5e007c24584930dea1cd42a286d112ab118432e830f92aa35fa00dc18916620c3c2488487015e005c00d8bd2861f07e45eb8b13084220b4412882b17b20f9c1874be989421a82187cb310bf60c3c25086a6861f0d540c485e117ea0c3c02281c3015e029c24180d5011e020caae848117d10c3e1aa96a7061e043437a80af014e0764241992f0432020c06a429589020a525fcd09d20e2063c80a4be397c616242c58d9e97c736642c68dac96272c4c0ab818928862f8c2d3817b17b20f9c5899713021a07e45fc84a109362fd40e180d5014d2fe60c480ae97eb419c5fa907a97c72c4ca87818906aa5bd49f981f90e6205ec5ec83e716265c4c0868bd7167a1f143818be317fa023c2f080af17b62fe25fecb3d17ae2f641f38b1302f60624b8981f90842207c4118be306aa5bd439893f30f8a1c0c081810d0bc202bc240848317b62fa4a15808317f3035498081c30a42419c83e8c1917ea09c48734bf5831e402a5f4d5ad25ba024406580d497c7062408680a6962707e45ec83e717ae2cf40bd835506221cacb53815d007e062497186f728862c4c04896370a962fd44b5930106aa0c4439a818917825a9c0c493f317f22f8c5f48bfd0322063c7d84bfda0aa41bc83885e7331d2fe68368fc5031640425fac18917b602ba589d6a706aa057401f8189014d2c1e0c48b13160d2fa664e8f29031a3cea5f1d06b0322063c7d94bdf98fa16346444bdb890212142ef4bd986aa07e420d4bd783f20d541f2841a97ab0a9ca1082a897a70d5410c802b2d4e00fc0ae4bcb88ce11c25e2c3e703952cc61aa81031661250603884bb128111661aa845897835c4c0bf93c92d4d2ef60ea82049753017c7664b8b890e64025bfc5bd09e52ca6c648461097618ea582c7430e8a20ba4c4c9891e6241c24c4c78b0f1244823e3cbd917c6161c5ed4391892a10dc5a941f9965207e4395927927062ca41aa81f90e560c44086874305d247d48e381d508226444102817b0a9214d42a392791052204c0818157072218145c582210d9b10c431b4391859664448ed86cd280a01ac58885dd27e617841c8440b97c62f541c98bca872330b49de41f986aa102c4c482d703f20c440ae8735012256b20fccba913120b5c165840b165204241858bc101221784238810d2a1e262420582d70212510c59482cb17520c2c5e08b05170a040c59186373146013c96986fd03ee0244299854503f205ec09e82e9265a1f1c59e91c707ce5f3c2ee839116fe198c5de4b7f978a2dfc8af944b1e364d2483d4bc5a0de41d466f8dae960b0c2c081810d05d21d1c58291fb040a0754306863b167a2e0a582c103021a10c4234860d040a2c140154bc1821a510cad699190c0a18dc2188447044212042438b3d0da2195a1c8ccef1a8e30dc6d983911b512ef66238c85190231741c88c149753262416b835517160c4491387350d452e2e084810d25052e166048c051779))))) (q (q (q (ReplayFast.packedGroup 6 0xc140438aff16262c8e591912096274274313904a83f3006c1dc81f906aa0a540ae4b01960216342c48d78960335b42c58d68881743e413790ce852b00ec05341f986aa0574069801b07722bfc043829503f20eec0358b010a8e2c4a0fcc35502ba0224b1b801b03f2022c20541f9852a0d540ae808916c658dc035808715fe006c0698b130a961d241dc83bb2b5a1b9c207989d177a07e4c4990fe83f365b40fc4b13ac6e2bfcad68459905a1b9a14ad63700d62bfc00d8295081e10348fa8b80852b0a541aa815d011258dc035808700360ee41dd840b2b5a31dc16b84590e8e62745de8b1303f20c2434486651b252c4e139827721650a561aa815d01122d8cb1b806b010e006c1dc8b13052a47d4b0b842307ce0fa40578481090a2cc45ed429587720eec20785f9052a102c2a58749313a2ef4667861d1647187c85f4b1386aa0574044963700d62bfc00d8b13081e2c8c205c7430e56102cc4e4b238036103c20b835502ba0224b1b806b15fe56b463b882d0e8e152cc4e8bbd06261bdc4b586530dc12c4e8fa961717012c0e3f88c4c96030a5484e46fd882e47d2205cbbd0625022e20791f480d7152400d808b0772029c035808b0122006c1aa815d081a0b4416b840b313a2c8c00d83b9015e120c110440b8e8e2c8a1c8cee50bc2033c85f90cb1ece07c6019954280d7151457f801b07720eec1aa839108160244045815d060a07c414a81f900d6092c18481e10bc20354c978273218501ae299806a83e3006c205835501220574182808b072214cc2a2808715fe0ee40f8806b8122178405784810906088406a806b179507c61dc83f905e22cf437e83e703e2178406a992f04e644820f8c5dd18323c5c0f890d48dfb0fe4178989d1bd63a44734827d03e308c40f882c28817006c1dc808b014d0e46045801b077615140438aff07720d545818391160201d40ae8103081643fcb1891a721cd102e14a81f903c20c24125840b015d0e462a2813d216642c41c886fc9607022c00d83b906aa0c1459d815c8dfb42cc37e8eda96032c04581408b86aa0434045815c960315140e18b131de603545804b138122022c0534b038a8a58c477790e70dfb0244580439180ea0a5458081f901aa64bc2f080af215e1eb40f0961283f32f8c0fc4295979a0e4414a8ce6872316342c58cd886130e44184858b0b0e2ed21c8cc7f191216245df430997be2ee214ac58919b90396247802a810f006c18480e50a760eec1dc829515fe0ebc1aa80870032007c01281030a8e14bc2a285fb0bea11841c886fd030603a437b870706265bc410286e716251bf61f38407011a108a1c8c56f0ad603a2043c0e50a5e0c2407283910dfa120c04346fd80360eec072853b07720c241c885ab091e021e3a186fd0de20cdc3a3835502ae151418998c9010e2c0a1c8c0e507220fa418483551032108c5cc82e904822cf45a98089177a2e125a9c35502ae15145af439180360c240728aff06aa0e44395830716a52e6e01d8bc89733006c183835515fe0394184872b16a715142fd82e916a6103412095ad05ae558a5c3c27720fd2d4e21186e7065e0934ad6439180360eec1dc80e50a760c245c583af06aa0ba41c88b53170b055c1894b538e0210dc383803f010e5982184c01b01ca2bfc1aa82e902ba151418285470bf62e141848b808723450c5a9430980360eec1dc80e50a760a541aa854502ba0ebc2a385f505d2040c182852f0bf62e14206830917162e1c19b8c772b5a0884aa78483091e0e425c3d89d0e8e31da5c2c5a7081a0b4c8b1830e8b4f659421140e580360ee41dd83550b4e043c072815c97031b9cad640e580360ee41dd85a72bb600fc07284f5847e2ef2072c01b07720eec2d395db007e043c29484f50a8214fc072848b091e15bc07480871709039600d83b90776169c087853f0a8213d427f8529167a576c57f83af05d216a424084830bb22e040c28183004a0f9c0e796f101ca070c7164b81890200fc0748b81170b4b74c518b8388c22c0a5c0c483010f00fc04393e896fb00ec9414b5f96be0c4a5bdc1b112552d9609980e909b6152a5afc03f25ba026a598d2690bf92c1e19b97ba95ff006c1aa8aff07722c1c04492829613129c93a4b07b2d20572580cb0716012bfe00d83b92cbd255624184910d51181e26d850e88b320b421141f998062f9c2c38bf680370d540fc801b065e106a205c48304290f363ae85b507c257421b8c3d906e105ee2da83e12dd504264f2802a8187277401540a589125ab204ac0610185006e5ec83e7079a2cf40fc817b2886006c2be849f012a362493c810908b21084387872b0e6a5a9c01f87ef0bf6513ca128b09105e124c35480ab01220294837840b0c0e199463c8c59072630fa303cd351b260e4c66a440b9b0634cc1c98cce814b1b8435680a50c0e16d46c2840b0cca31ea303cc2b08161994609440b985e16d46ca40a59af634c46bc80a51999025600d849f2a1e2bfa00dc40b0e6236241aa96f527e61f0c411881f25a607e43038955012a2cc400d8bd906662f5c59e944305d22e1432c8b830cad25561aa808f04a5181e1aa96f51b124e0a205c1f908422d9404a8bd912aa006c1f38bd7167a07e40bd8b7b2396181c2a485470a6a102c5c0460781d6510c303861316be15142998bc117422df45f58ba7181a) (q (ReplayFast.packedGroup 6 0xa8416e86db0d161e1c80c4bfb97ce187480a4bf797ce4054c8f900e97cf403c01984a117ce2fda5f9c6132eb52f9e49d84a1201e00cc5f98be72022069c804827517ef40148e180cf1e6e014425596af2bea0a5c80b8bebab8e2faa5f3c4a1201e00cc2148bf7200a470c0678f3700a212acb5795f5050a0a5c12d90170cf62fac47091bd118624142ac987917cd2fde2508033046a580c47088eb11da0284ade8f37019e4f3cb7c9017002e5e8ccbd900d2512404c25e985697e7128401980ad27e6033c8028f3717e308d46834bebb1fe10fa5f3d019117a404a5a0cb4112052f8e3d2870c97c312fc36b92d097bf57e48d742dd818e01a416e97c732212f7617283d322fe2efa1e6c5870fe60f325edc34f0e225b9248bc71516fe245c3a84bd986961c546be91f124952f5e07987ff243e0c6c90b4bd386ba46e25e7c3e912c92f362c593032aa52f2e38a84d107f52f061f8981c977f1c741cd82f686af0d5c39592b72da12ef6bcd91f123e52eee2b985d88ddb1ba437684ee976f0efc9004bb58246052a5d3c3b92eed23662de83e116fe5bac48e898e82870d2443888d922d6050a5d2c72b2da52e860ba8376973f1cac1ab8312827304e4af04b9d82460522472c3b711c92e6638d82f91176212c489898509de1bb43ca4b8bb2fe48d43534b85819e47025c1d3f3093e18cc9da929f0b421aa25bbc1a72cbd2db633884b711fd2d8e13c81d30c4e19cc8d28da5233223a41c7975696bf391474149298c8624a20b3c5f9250d059606d827703a64d340b3883f10b6227c05a81652b092cf6195831f04a647a2598c0cf236d2c06634894b0fea1ffc4008dba95ff187c44b49a98fe22a7a3b2c4a90ce2252447e98b112a622cc8b9828f229e464c05c82bf2d820f54a1c85bb2db21d94b3246fda30249bc4bd4609a2da57d2303d1810baf4bbc4b4445d9352197c4d54391a5de132a0ffc5d707ea04dc3f487030a4107e61ee8121117d059e44e81d3269600540b39584830718bca0c406b8bda41e200dc01b00d60d5437e815c820717a4849408b8ba22592044d05f17fa4172041c273194901ae035873500360ee41aa8295007602bc0418483011221d40818afe8113006c1dc803b015e120c14a8083179217840358735060a50ac303801b060a0ee401d80af075e0a54041806b090650ac242809117924a0c06685e103fe103c20b808b0112184c1dd83f90a96144409981830356073ca42839103f21824580845d21ea4e147ce4b01a1ce4e147c34609a1de4e147c9445d894a1324481890111c623b4c14843e872307e489e8fa7334e44d20ffc08b011201ac39a801b07720ebc1aa82e907220c140ff86090122020c05794d509061214211942b07ce11740c181330a95117626d845d01d1182600d839107724e0a2d3c4350862120c2d4850e88bb0ccc1f397db0306143c2bc9328889707fc0fb873505d250acb4e80e502190e46035835502ae21d2086c77d2599022e035808b2db6055c1aa808b003601ac0fd8b012db604341dc844b014d022e580806b00360ee41aa8b5f021a006c1dc83551602022c2d380a6844315d4a1b408b960201ac00d83b906aa022c5af4219806e5e42045c5450115040e30482188117006c182810d160214ec044806b0e6a0d541c8822108460f9c1f48b630c0a022c31f852f16d9022e03583551602006c1dd8735011214ec18283910442108c1f28b630c0a0fa41f3832f020604341748b31011665c43538b770cba1174b4e43918e8e6462110c01b02060ba41dd806b0e6a14ec182840d0a5e62741c882209663006c1dd97bd2ec60ee4035853b060a2e0c580848316622cf4110c22116c52e0e5c592812d9610922d3c2d7084614bca8785a7015d2e0616b842296bf21d4297815d03fe2d7a5b1c08932312d7e14a80d3179202bc21185a78b4e17f25a9cb8b2d952cee1f282cb08452c4e1f282cd08452c061aa8b010bf2151400d806b2db621d40ff815d0e6a0ee41d793f30bc2029c05792e10106120c24284072856060cc214b0180361bf603583b9060a1bf257fd9690bc218fa27ad08700be427a044c01b01120ee4086928300d6006c0448305077213d23e3c3e90fd11bf6cb484f58bc210921c8c431086e120c5bb863e811301ac2a4801b07720d5443a96db03fe057404480830dfa027c9f985e1015e4b84240848723ea1cd4bcf8743081e62748fd96a523b5027e1f488130845022e33d978c811307fcb6d874305d2022c04f406b80d61504044424b807e13d2044c01b077201acaed9383003601ac08796372bb60d540ae8089177a4b749e498a3012214a41dc80af09022e0a043d22f1f7d01ae00d839100d6021c20b82d105ae47d4ad6408780360ee4125806b0776021c0fccb010f8d021e00d81f9077204340578485090201ac182808715fe0d545898459084620ac59d824f2b592cee0ab81f896270f9c1f4840f1661169e242848107ce0fa42f1444b85a2169a1c8c1f9021a006c1dc80a6849707e4086801b0772029c0438aff213a07e40ab824b15fe64bc589801b03f20c140358087077204f406a839104ee333a125cb1300d607e4086844b00360c14081808715fe0ee41aa9121217e02bc241911702ae3bf412580cf2e363e1a125cefd217e439c13e8231188a08541254b1380d607e4086844b0036) (ReplayFast.packedGroup 6 0x36cb7e4c7f8bce1564b104c77852e09dca2c4c69897e2384ba48bfc98bf64441704bbb97761c32627c0cf2df1313613e9054986f09f411894de985f0a5cafa86af284530b6a4d94bb12d130663b18370982f02fc90a4c15836257f42b19760982756bcafe4c0f846e5a32601cc03180f09c48384c0580ca05aeafe81b10ac6036c0b5885a98070ac4137904f008a3014032819b0bc2029c83f909503863d5c06a84ab05165e9c242819b2d7e4274b578c070172428c0d596292622300c4814c0584de413cb5f909d0562157c6028f57038641fc84a849b0bc266240c481a11daa3f240178e4b211612f4036972508d21184851963d2c6a179c2728bf6981b45cc4809628980b0a2c137904f2d7e42741589095180a3b5460390a318135b8cb144c0789565abc4c094852115301684a80b12d7e427403a805101aa57d48db95a110b641fc601d5a71f912ff647091bd2b2e24142f2990c97f74c74975932697cf5edc71a46af80a24e4c42e95f4812b22a4c6b963c80cb0254032900704e609bc1389015200a40249f9804532d22f247d89011201e1abc75a802f17ce392c805991520191abe8078065200e02541379005008a09c48048bc9202209cc80a99691f621284cc48f3709560a2ca99900d27722d548054095812a403a143c23729bd07ce2e581ca83d701c43298462812b019480381f3200a08cc5fe84cd121222c415e8287201624045fd901103d63ad404a828b1e6d025614280cd21be55e48858095201a405c26081ab20261abcb9141eb80ca401c0f9900504662ff4266890510a6240c4488287201600c48cf918d001640349be81ea97f7019480381f3200a08cc5fe84cd120a214c143900b008e4ae475a8031231a2fea5fec1f3200a2ff479b8c032e363ad2601cbfd1e6e12ac143900b0936019480381f3200a08cc60196b3057a002c000805d115a403444893532e85300e032828b200d2ff6143900b03e640140329007180640445fe85e71d6a404c0188e4b2e4a4032601c1f3050e402c95c8eb5093610c40329007200a08cc7078e0b03a653dc58b9015202e30068ce856d0ad651849b74bfd9c1e382c2f3901308de1304acf4bf7a5ea13122c0c649051a338a143c1f3200a01948c4900683e70a1c75a81f32016126c5fb93b9201a66244b48f37120245cc2c040d18c920a340684bf797fa2fdc79b4bfd83e6402c24d82871d6a03348e04bf7a02a019480387658956536426441f3850e3ad40329007328a3cdc25584c9120649b40f983d7202907ce1438eb5328a3cdc03290070956132448091730b02403448488b11206238c44e93f30eca40448ba93b71f62019c219843d087e139430991dd02ae51140f991088ecb5afca8790091f621d9401b8229087e184c332846d04062e9466a4287808a01948038e0f1c160a1c8088bf720162e0c950945509fe4054806963112d2392c309862d120600bc8a1926d1f625d1cc1e4bf7850e4044b5f900900ca401c11b80dd2a8e403480a84330eca22c448495350992405c253918b20251d960329007057a0b0c1ff90192ea60a3480b428780ca401c11b8e091c1a1d9480580332a8e405425093f317ce3ec4cb4900917ee133448489051162214c15e82c300fe01f414383d107fa014c8f54bf780ca401c06e900d046e00ccb468f37097a01b42198e0f1c1617b42f390192026146c2338643128e184ca22863b294a46725f3c0330afa03ac27493b703525e4c8de85ed120a4064a9a9595202d1d960329007046e10c43b28fb1005e5a2cb46900d1e6e11a40369725115258f4b0890130a4604cc2f3915b18dd1d9624d8065200e141c02593b52c62403480a86130c0d0a1e0328287200d16060328981200d140e28196bc81f70a3c4a4895324fe1d9447e88b31212453c15f87fb2cd1019603290050b023ec401a900f01f63ad40468f37095651a406990152cc646dc805458181f63ad42c0900b09364e2a2c0c0fb1d6a023479b900f00ca650c80242d980ce11b48bd406581f63ad4122900f011a3cdc255946901a6535480a97452382402c24f901100ca3ec40d480372bd223848de917311da241426296290bca17b48099019290a105c80682d9050a595a032c0fb1d6a034cad090092382127c808848709025d148059469202a091401f8e0f1c16055c8ee9313201a008403292dd12a219cc13c97e7244a2524b918939267e404c80b87e3053e1b5207dd00f0b02402c5f39745019e3cdc24d93f1008e03ec5fb901727f24054add829305222ff480896bf2a1e40247d88279005e38945fd4bfd89560144264890122e602d4481926d0ce638247068951201206847d8802f2a86050409f846911824034444972303692546339827912a12fde807858120162f9cba280cf17ed03ee2c0900b17ce5d140678f37201e56ec07d8297202d03ee2c0900b17ce5d1480780cf1e6e12ac7a09015099224144298903010249b4b1e84e51152184c24d93f10312382470686730d161a3413c90092d7e06848088fb10f0e00bc07d90192d1a04fc36d84172b9e35325fdd45520192fde9838f3697cf40145f38f372e36403a5f3c5812016011c06796f929ee40522c0cbe7202a1604a7b90048b032f9c80a8bf71e6e19cc067900f006610a47078e0b2382120424f901117f610fc47488e1237a49fc4828581202e))) (q (ReplayFast.packedGroup 6 0x1c9c6c28dc719fe180c17982f920dd088e3a987550e4e36143958d190e5235bc3928d97044617046a783e70846180c1a08dba8c075c0c66b45c18e5235bc111812b0e4a365c3958d190e4e361419f839b177e5c2c0f180eb18f658dc5b34223825614d46b884d10e4a365c2a38d7b0b0e1d543938d850e56346438786f90e8622ec4258913130a5c1c2768be50c06170467f82231782362c3308c7a8c071d4c3958d190e4a365c1f383ed1a9e34e46e296928b831d4c3938d850e5634643928d970b82353c1cd8dc50c3a1e5a2e0d62305f30ec46de8cd6829b1cac68c82e50e4e36146cb871b172603d41a182f9116a22ec42582ad1092244c4c286eb0a9a14b46bd8587029a1bb430e87988a9b2e4c38d84e5156235c42a6874109a2048c4b185152c4a179430184ad0ab224bc2e046eb8e5635f468c422da3ea34641a182e51bd60f4c6f78d6f0e5214e429387591af635c463d87410b661bac6cb839b100265448f388db045a2302375c343108a335c0ef82b90802236c45c891b0dd60bda422c38107320e0c5f28d390b4221126f7d1f51a320d0c39191f310e222dc925839719ad37ae0908127172614d46b84dc787ca0d745e986f50e4e371c63d82c50845371e6c286611b2255dc6c54dc586c6151c8f28d7b1002365a6e1c5a123a137060918bbc91cb05d41f688e49b7b096469c4dbb98f60b445b34db1ad8e1a8a6d7c7272f3d36a6a02846687b305841ec4da5a83e032a6cfc3432df526de07b80f3136d088e3a382230675367636582230da1366624c86330d49365624c84468c1b183432c8437005535a601c867304ee495a6accfdb2046625c86b4cc98c7a5e0a5f9ccc917e5351e3a494c0872317b41c8936a9783085c5e04d419b6636d43ff8d529a6311b4327969099f345cc33888c3001a464a2b2c6490aca5e8a22fc7490e8e117a67bcdbb1b7a1ffc6ac44fba28613ec972956699eb0c9419081ce8d2f1a5c34f8494999333d466487f1198d33d63fc87f519e92fce67c8ccb0ffe33da5a9c7bb16a52936a51995a935306849f84939949a3d2449c8bf313523d5c2188f4d0906007421a80af179206847a98f2509d209cc9b68a38949b24e46a084311e9a120c00e84171eb602bc5e4819b03423d4c7a88065318e3c9249cc9a91eae10c47a684331e9e120c00e89390156034c749938f1ea124e67a589a91eae3d2413f8d410842124424784370912009c219893908360cbc1f183e707ca061c69896f31eb20a34526493993523d5c6a084311e9a10cc7a78491086e12241918321054e34c449c8f589a63196436788170da92fce5f98f471a6226a47ab8277147d2fce6a38bf31e91351e6a084830052007410282d1238134c64d48d6897e726a47ab82731a8d2de624884830d4d26a600e8483015e26a45e48d309353007424180ab1a8210c47a684331e9e12446f98def13523514210946905ae3a4c7a886a5006612945f949a9935225543098b789a8335047a84d6d9a6a1a9a6a0c4311e9a35047a3843330563d3a6a0cd6d1a82007424180ab1b2a3d5c2188f4d08663d3c21b8637239a1cd4bc482291b323a4c01995e29b3300740138093011e299c4de8aa1023203d47924d95803a120c05580af0c262de47ad8d951e920ffc7a596bf1a6334c47a94d9588663d3c2188f4d01a63d4474984a51b2700ccbad4b7988623d342198f4f090637cc6f78d452bce3d647a88b792ea935b66a08d6d1a82364c6a38f569b27120c2188029003a10cc05582051ada3d5c1398f492de20b546c3c471155535b600e8029040a120c05584911be637bc3548d6b0d4a35147a582d51eb60ffc7a44d6b9a6a25526a3c4311e9a187451f4d419a8e35047ab84311e9a120c21b861d152a47342128a8f2d7e4fc47a981a109d23c926a3cd471e9535a67ab84310c3a3d326a3cd411eae09e451a4d41946a35047a48d4704e23d2a6a3c4311e9a007421a8df31bde34d4cb48bc912aa3c947a984e926da2a3a6a0cd410db22a626a0c4331e9e10dc7ac86551a8135163ce87a9259935063248a969a67199454d49a99e963d6c6a08f4907fe1084699878b1ea628d41d483a50726276c5328a79033a543c5d28c9913522a6a6a0cf5b1e9634cc3c48f5708663d3c2488483086e1a9c36c8f590caa1924520839f074a0e4c54b8a6f15020f8c8d54d339e9634cc5248d4104f23d5a6a0c4331e9e124424184370d4e1b647ac86550c922bba699cf5b1e963d2421083ff153934c624881891be637bccb4819b1e4a019469a86a90c2634cc7ac95951a623d6a69ac7a50f6e4b32699c4331e9e12bc2af84311e9a13a401b842708824f144704d3188623d347a8855f0bda1334c4b89031e4a248ccb485930f163d2a683c8e7235223a493f81910f1e165423e868a99fb15643c3917699cf00cca634ce3834e63da66fc0db0abe13a49db88e111ce45c443591a92b2533660218195250533560cd85e0999f1a9c352877f0c2664e2445c62329910f661ec9265036a222c4654ca987a2487a653c3ff04f60afa35cc7cb257e1ae423e86430b7e1444c6446038e321d7c30186ee994b239c8de91a9120a5cb42c74ca389d210a42c88921124a230c8de866f27464c9a650c92311ea548c2c94c9d8ab26342649c429330532462f3924e991b1e1c34992c882cb00d40b24c81806a) (q (ReplayFast.packedGroup 6 0x24e436289af135a1fc44d550eb9272438c4d1c4310866024c23842a5886210cc83b4217812e093cb6386991272120c00e8217054a43ac05542a5849e488c80a8093135a26ac3ff89a2842f10c421b863d0e6a5dfc04b824f20265b1c34c86431272085c152809317ab2ab455787ff108e2a32152c939135a26ac3ff88471345085e12784910046122436a9249042e55cc152835907860dfcbbd8bd521d7024c871caad155e1fc45595013812e1b92740c431086639e43248e809623180c52742c584e208ee218843321d619248714097803a0b1404b82d52df1025e04b82c516221a6421984372026195411d893923b6479c8f49162a00f401c52351e9a032478c3319006a2c7458c515500795f20e7c54d4997a00e265a8f3c01d05ae5be28f1c4310866440c3249106812f0b145888699086610dc8098655012e24e4b6382d322a5025e577893908620074011843323b62bb48a987fd05ae2aa456a84710a8a025a8edc437086200a400e86ab22171c9c31e4b11886610dc8098655162210c4219910b15512c4658882c4a3a311c42a48096a3572a9c32f8aac962310c400e843328d25be423882d5154e198450d42c59c72124424186a50922120c80986a73266469411d84352cee2c4416251a5886610dc32a84311cf23a043248aea858b64cc1628dc7805200746e3519984b22972162c9392026291424884830d4e1dc421984370caa2bcc5758af7150a1fe454c825914b60b148bb517b95e62bac8bbc663144d45d68fa86f922da0d843aa8483086e10c421a97890c7a4f8a8b6c491090647948dc87270d411be618f86f92371404e2188433047639ec24484910db25704809916d162235f28b6c48309224e9a809c6d916f12c462488483086e12247d1876b243508ee49c84910862122411d8b111d021b64ae04b11886210cc73c87450e860ce43a3848f0912009c3248aed15e21fc43fc87cb15de2a5c73e83b3077a4aa402f8b108477120c00e9013047645b416a80aaa2a7454c577516d8922120c8098e391a6a1aa421884370c7a1c9c21986d90caa43fc885d46908e140665238a410cc6284211dc4910906404c71c8d350d521b64014801d20321aac10082fd086610dc32a823b221545ae3fa8a9aa2c728643ff8a28a2a72bb43ff8a96847710cc21b865504762266577840d95f2198c515423b80ea076c21984370caa0ac449c9153155a2bb45148211081a2a6c40083470fea2b6c11d8afb198214ac2a2889914162b344e58849024e052a8a9c9390ffe103454b86631431103671c802900462c4c16b840d044e054c989510b886210cc23890ff943643be55690238cc62aa280cc939086210cc12296c705a6405e2389015951a2ab43ff8aaea02738e46b6501195ee2bcc3fc8a9880d701ac83d500f95ea2bcc3ff8a98a01b2b6457a87fd15e5402e3b58af70ff22bca804ca6b0ff629da803c66313553e9e10d8a18927324e484c4f9390b6545c42e49398862420c7c99065003a3e9cb7c80cf28d224e2802c661155124e62198483211e3b6449c803300a2401421f8613275254c485650058866423c2478489330e2ff4853500388e20c3a7edcfdb070a0e245244fdb946a0e4c54e4fb39f6628d41c58a649f670e141c18a2e9f633ec451883a515113ec61c5838f14913e9e8558431210610cc84784a51f26419424184c91206238c8d29053238246bc0698ed89f2710cc84784a509061324480917313023d6c7c999891db13e4e219908f086203748414f3789221224798c74706660cdc3a292909e37120c78bc01d01553bbe066847083cf003c0f349fd937e29a44fe8a8f05ea479a6b6c491090635b266fc18b006e337a75ac72d0c6d3a462608573333d3a0e13b97f4830712640c14e0f807a034c706c195014d382e091834f245a1d42704c32524b937be2b796a09bd717b4c7e4dc7ad8e1aaa6e2c0332edd36f68d98dbba97654d26cfcca112050c4619183112cf5365e25397949b1717ac84d4d85a00617ac7ff4d7d9b3a48943654d718ae259da6b7c5732ced353e8758d3985163e3268cc4bd08e133fe6ae8d530fee358266bc32f0cb248e263dca4d09321122618c63b275e081a5f2c43733011ba637487d08fc7196432d860b0fc612fc3684bc1865e1f7432b4b99896a15649a84693ac7a22a427286130d2616525c9c02f09d2562a5b3c42911fd2ac61af8bc0930b1dac39288090f7d0c6e2d89261055a5bac18d95d2925f16849c3490f81ea367a423c35905a649aa422c3bb10460d44166986a8f8b1dc43e246eda0d641c47a598b520cd1bae39386368c07297c3ff8a5c8b831c4490f875106364862278c4d1173a243c278454d8e221ff43a842f985f220a46c843a7868603c438e83a7108d0d061dc921085f305345e942f3903e2f4a116c3ed02ea0dfa111c12323e505363958d190e5235bc3928d970ea61d54111822d1a9e05341c0838f1a720f8c20f422d8e5634641118b9306861ca46b780f50ea60b943938d850e4a365c116839b2ab622d445d884b055a244c2a6852d1af6161c4008b9884471d4c3958d190e5235bc3928d970a8e14d46bd8d71044630c4b84891f23fa0bcc6a7833f07a60e6c6e2840485e71ca46b7872b1a32088c61887251b2e1d4c2a38d7b0b0e14d46b8870f1bd657ec07b8be52e12246445b85b30bba) (ReplayFast.packedGroup 6 0x26c4089898913d61f0c39287bd0ee20f024c4c2f113a227a42cd845d13b6025c49c8437086210d43bf87f5131227b41e2907f23be1e1c3948fef01ea277a4eec9d10a8e27a24e8c59b08ba276c04b89390ffe200c3fc89eb13c627b43e1956522ca0e04397873113a2277c4eb8bd9136215144ee459b88ba276c49c848f086e10c421a80272422166c4f488030ff2278c4f6874522ca1dac71c81810f4e4b3464c873113b2275c1c190668b3711744ed9211012e24e421b84350e86166c4f187fb13da3f9e71c87a71309166e22e89db24221c943a184370862007421a80270b36151c08a89df136239ec3d392cd174a1dc44eb8fe713b1484649c848f090616a44f585ab0ffe14e44f451fb95e62bdc3f88af4a3ef123c39485a6a3e3124424491eb87ca63ca8f3c16100c93cde5238f179422199451f4d878b9e47b222ec48308ba3c5a59dc43708663cda22ec45d2c4e2cec218843301a6361a59dc42108bb025c2188023091246941de83b10772479c8f5835908462cec373845ca3d7025c69c91e90dce46ea8f4c43120fd479e21882d705a20b2c69c97892376430c4a18a179422285c12c8a12a3772914571868915e94696241801d015d2c9e5938ae29a7310dc2188029003a109431b8307040111761f3845d1a72296a8bbc43708660c8c1ac865922f545d68ba917715be1fc456e51778fee1ff457e517595f22bec3f98adaa2ab10dc21986c122a9250e4a181df03c229b28b6d16b15fa1fec56e516b90021fd456f441d883a2be44018adc9fcf0e0c07a8fe6a1d714dc55e4d4f95f61fd457c4d3981962112512c939083a1ffc3fa8cc115f521166a78297051a3dc2278d06707fe415a20ec7ff10022b6a162c9cb0ffe26ea10bc77d2cee35aa0a6ca250862008c24483e507d20f9c5098a2d014a032c3588d38812f025c21b8433042e0b140a684f10d32265c20e88450cca3e9e554821b1435265e21b8431005200742198aed15ca291c32a821b0d8228a41028a5d03c20acc8574845858a13c434c8e39042e025c2488483086e00a400e84890866107433288450e8a1dac7d18d35240208244cb8f378d7e19524cbc483003a289412780930155211634c8e391272265c3fc874d1e6e289442280a50dc921161ac8029003a211410495729e6f10dc21987470cb234d466bc3232375265e21b843315e2086c516474d886e10cc7d38a96883b1a6471c8939086e10cc57087470caa196435f8d3506460cbc574841d0ff22a52278c433086e025c10b82c5029a265c27886550d82196435f89390e9a2c445f982b30e9f10c482b474d865e499a278c939086210cc576915315de1d3c3a687f10ffa2aa45788ad507d2151423885370a56271c03a8abb159213c421180f506a229ba4cbc14d058a085c04b8939132e2bb48a98aef144a1fc41ac926b15e1265e21b84330caa10dc219821b0d7e28a451587f1145905361628097127210dc21989970caa086c32c95770d7e47dc191832f23ca46e40a68423153a2a7c3f98a8d0a862a4a0a6d1f5003a00a410389390862335c0a68ae714be0adc85781e314e9053649c88010fea2b7c2a1814c99af28ac3fa8a2c932f47d43a182c51c72085c2188029003a29bc4cb869924761c9469a82051482289417981df1e6e2a5a4cbc21715de0b142488483132e2a5c6d786a8932f47d4537871d12720cfc400839b15aa151c29c89c71576492c45d8849044614b4564445d892210dc244843319ad0b1610b8097086e10cc575821b0cb20c8c197916d164e0b142118a98842f085c4cb90eb08ba085c8ba899721d643fc2188ae315322de473d916aa2eb124424495c1234945ae522872d1a6a4b34c3f877114b6096454250ffa2ee2bca875d16d06ba2a624cbc217132e1d0c8ba4eef8cc2289a4cbc217058a117632f8af2858b2bcc1fc8939086210d43a587f9201e2b8c57b87450ed664cc73d9676842f24e4014801d1c72085c4cb845d12aa082491d8731058a0eec777865f0ff22ba4809c7450ed64b32777c217132e255491d90ea87772a6c32f8a94858b085c4cb895524763bbc22e8029003a082432180970776404c16291e2a1d746ac4d189aa977f0cfc5df5013b0fe488c0524eef948e197c51f445d812e265c12782171dde46ac049845c9ddf265c10b849109064bfc354499b94da2ae44e28ac706863bba4cbc2171c72025c2188029003a255410289971336288c32f8a290e8647d48f28d35142a0d740f28a191e6f0e5c85b499b886219843318ae523ea4794536835d03be2a5415c90ae932f28fc3308a10842f085c8ed89970c86085c8ed90190d32025c21b8431003a009c21986e5133618f4bbf870f0e6a1ccc79b8663134229cc55f84710122077c4e5811901ea3f4279bc643127210c42198a2b1452458c50a8a1d0fe21ff43a78a2d144243fc1f487e90b9211c40488a1f00ea26d4777c0f509e126863318aac933718c4321821723b6406434c8939086e10d44cd80a523be26848b18b110cc62f5612c8a8693435e2404b835124d5267e2c389e29337085cbc491db0d32025c49c86c5133e0d44c3583af1335267e8b1866315f245ac57d499b8862008c013843308963cdc77790e2842f1a6449c96c7042e43ac4d18bd4842f085c31890132d8e1a643218437086a479c05291df1336267c12c89a0a3cf)))) (q (q (ReplayFast.packedGroup 6 0x2a62355c6f920251a2624784830b5214e42d5460395ea200456c459d8f0230422cdc48f004e06146c3818088bb353c3ff87f915f9078633993451079067e71c92cc812f025c0c491a4812f16743c286ab0b36117404b8939086e10c434486370de61cb480781e11a9e62bc3018a4704b22a1c8e283ef033e0dfa0f0c097086224e42ce8689086e18dc396878503c2166c3ff89da8d131a244e881e08dc710dc218974a8d131a244eb81e08d13025c21889390b3a166c35587850f4e41fc0f081fb13b61ffc3448ae48c3310dc21886ea8b3b264c0f0c6ab0b3616740f096d1034a2e7a0f0c59d0f0a1aac2cd845d012e24e42418431003a18643ff87f90f4e403c57e907f14921b8c30182b513622f24055819d238a0b545448a2b03c265ca3d3c9390b3e0efc3d346198b3a1e14355859b012e24e40d386190b3e1e9e39892130f01186649c8097086241fc57c8789216e09dc523459d812e10c440286190f4e41fc2ce8af90d131a24523459d8c32201430987a70b361aac49c8785083a167439c845d086e10d43ff87f914ea2bf48ef8a8907060f0c21890b703ca292248acad910062bca3d3c9390f0a18642cd86ab0b3e20143d3880314e626240f28a468f4f2b6c3d3890d8cca28823d3c4370866086c32f8ad48f031e0456f87f915b51e0640187fb15f518663c286ab0b36025c49c86190b3e1c943c087a7130a1d6451087fb1459213657b87fb15b11e9e3a186ab086e10d437c87a68f0318642cd86ab0b3e20143098785012e24e421887811286397a3c0c7250e8610dc21884350f4e4b344c287712012078c85b838314fe1fec54546198c322abc355848f090614f42a185a28c3320143c286ab0b3624e424784830c321e04426916b0b46198459d853d1551213604b843120fe20143448b868f031c64400857d14e22b6429681e30b3a2b2c5df8abd09a2277445d4619900a1c643c2893910021aac2be859b012e10c483f86890f0234cc50a8a2105ca16742968a1d143e1d0426884ed121a2454426884b0c322efa699c48f09061d6439485a3170f150c51b48058f0a1aac2cd8097127220145c3872115ce20045698bd98a862a9a5c3c431084a2b9c3ff8ae4900b10dc218859f100a627c569880315c9201621b84350e861c8456987fb1fce2ba23c2c09708621e14212845d086e10cc54a8b8717b22a744028a1904364bfc1dd8a96900b117454a8bd9153a025c218907f1c721e14355859b086e10d469988050f4e250c7304d3388ba34cc218878508ba2f6454e859b0d56167c5498dc714ca078c85b80970e4a1efc3b88fb314f1371e22e809712721cc4b6887bf15361dac3fb8a9e97b3025c218907f08ba2f62402c3bf17b22a723c2c45d0f0a2a5404b8431100a2a7483f8bd98d1228d25c3c45d1531277648984ec900b1e14355859b08ba167c5498a9908ba2a54014801d100a2a6c91d98cc900b117449c87f7153e2cec32f8a968f0b1aac04b84370862201475a845d03b6025c49c8a9d086241fc3c287890afa123c24184370c6e473439a8727151e168c5328a9b0bca1fc4b7688bb122617d4276906f20d6134c268954a900b166c355819f08ba025c21b8431100a2774183863693bb2a7449c8029003a0f0c10096c715361fc48b08a9e900b10dc21893728d57166c22e8097086200a400e86ab13ba2a743e183bf100a08249038a98900b11744ee8a9d012e1f0c51a83bf14ca10c490288051529277622e8097127210c44ee8425152a555c59149dd932624e404b877f08ba403c54d87f1153e2cec54b866322c6277437349d1805200741044993a3ea1ef6014801d1b8e0822355c6ab1272025c21895588d57166c04b8939086200a400e86ab13a21f0c1df8993170e0824396920720161ef25c3c097090600740558b872c3629125c3c431170e26224c9c9d10b36025c3e18029077e1aac218801d0402481479b8993005200741008a15100a288a4c9c43113252746355859b13a2276e49c8af90ff22bf404b843108ba403c83f8a4913ae276c30182b513ba09e412c90e11512066c8b049dd886210cc122901693b70fcc36292ba93af025c21b843100520074102974b0401274649c8af90ff22bf404b843108ba403c83f8483003a29243718603056a02ac4d882d5145641140f0c4370862077c0f08a7515ce1cd431f49b184ee42ba371c0970906007436280ab059e1b8a4c4c43120891c8621b843113111aae014801d0d56371c8fa82088d57166c04b843708621c8435589898e4e18fa390d6d103422e7a355c6ab15ce29244028a748d57166c04b84310052007421a87c30e4a1ef43b883bf13121b3410486ab0e422b8c5368ad3147e4bfc2a38a23138a06840ef850f1fa203d455c4721877e00a400e87250d9a0824218872114e24bfc50a899392864112390c3bf0052007439286cd04120e04218833f0e4247a44028a4514624bfc5088943217e0bdc33988b50d1e23244a7945323525692402c43103ca4112366c4370d991aae39280970f7a1dac2cd87c3077e29dc52580290e9624e4218801d100a2bdc4c992ff12461aac51681df03364074ad290be931324e4218806a8b37117404b893913b6166c4e889e9131220043fd89eb13da1c943b587bc931327444f4898923ea275a4c4c9e313a227a42cd845d012e007401382f113ba) (q (ReplayFast.packedGroup 6 0xb5c0554217841e084452c42138236084c15482f7042d084e08d8a9b1272058454f82f714ca1c741a287fd1526084c8f68a79071e0d6c80a4371836201921adc52b0bfa2a442be85450a6e26ec54780f52496589448988ba8427046c49c8a9b0ffa2a4c17b8a65068a1c741728161153e16bc2e485cf152227e4093821314f21d8c1c7835b137640541ca896306e10e5608d8a9b068a246445b924b06e314dc5474213824e046c54d873b1272403c0b08a9f086e10d43bb91df28de62bc35f8b1122a60f74109831d123a197c4b18a950e662a3a1adc11b02c22a7c49c8a9b0ffa2a4c2e48a910b9e27e409385af05ee29941a2873b201e0b9429d8a8f12c6246448f8bcb2cda2cec323915285ef47d408d8939201e058454f82f70e6a2cec1dd915285ef1d1417492cd201e2a6c59d9153077610c4bbf81fb0cc6458a154c5491519085e532841d152a025c4dd8217151e2a342988a910c46370210bc53d151907fe0ff89d5072a28c20ffc3a9072627620b0c11b12721f240ff91fb042e1fc454d816112721fc41b882a907c629cc014801d004e108421183b106b20d6c52389e9145208044e5811303be483a154c9390fe22a1c1b88e0914e60e3c1ed871d05ca1d7439e84350866291c1d38a5d07ca45545898aed06460cf41ac835b05ee0aa451489cb116a1ab410892610faa22fc2d781230a422b321d3c9390fe22f5452342f7867a0d6417b81df145105860ff811b1272085c3f88a9b0f9247ec8ba81610772108416b8f1a82c30d440c989390fe22a1c4f48371084638241f3801b1416272c090816086e30b5c4d5419386a20f8c1d7841e82c31d741ca837102c20f6446585bd110a2b340c9858d0a462afa19fc3af08950436248848f06660f8c086421782362a7449c81ff0f9247ec1d3833f042d0e9e1d38aef03fe103210bc11b153a24e40ff87c923f638e4248848f086a0d64169824d0dce108c210833307c6085a1d3c1ff02362a7449c87c923f610dc2198659067f26b4197832317010b163328ae683ff07fc16285490a8614f44e6853115ba47d45608acf14ea16c409180f50686258cc82891e858b2abc0ffc41d12721fcc0ff8ad3083a2f620ffc75d12721fcc39e80970e320b142a485430a7a270c29891f5156e2b140ff8a6a858b24e43f982c5154a14e455042c58eba24e43f9873d154a025c38c854723ea14b44de8a67154607fe268814785ca188c30a95d52f35046e49c83f902361f243fa878103fe117208dc14712720fe480a811b028e2be449c83f9201e2bf459d91530cc6458c4d189ac828f107408d8939028e180c0ffc543155d051e08d8afd16762bbc39f91f514ea0b9419f8aaf0a7a2b040a387590a6215243798acf139a33840918a5f23e60f44109917c828f2b9c3308a2a823724e4400811b028e07fc162916d0c0662bc37987590d110b160ff811b028e14e420e83c50a864554559852d315e1bcc3ad87770a8e1d6450d8aa1154e26f45518a7b15520d1c108871b02461d0426882e7079e58520ffc11b028e0e9c0ff82c507de1be62a18ab287df33042a1841d1556286c55386bf20090b162a18ab3058a1bcc3ac41ff9272200421b843322da29540ff83d1158a1d041f791f50eb2086c535872915aa0b9419f8ab704262a942a489c30246593a1f7c9390c061a248b643a78236051c49c8801074e45b43018a5514060fbc344c689083a2b4a344ca211676198456a43ef87a224e44008437086647d43ac821b14d61ca456a82e5067e2adc39f8213154a152434489c2874f046c0a384370866150c1d3841d0a720fbc8fa821b0a8e1be452889fb1552299c4de873f04260cfc0f2812117b91be655c8a57140a2b8453689c507a21cfc10982e5067e1a26aad812122fd0fbe08d83ef074e051c20e85430a8e47d429c86891566286c59d90048d132ae450289c5144629b409081df17791076b6391da87df051c1e2c54315550e9e08d8b87028d088e21b84331f4d051e49c87ff13d2051c543845d07de1ddc8e2819b06fd051e49c87ff1272088c0a3893907f2403c4d582cf0dc9051e1fc8146844711741fc900f0d8a051e5888259148d046e1118189003a009c08d814723ea5bfa0a3c11b01d60e8449c87ff07f210dc21a900f083a117459d91530e7e142429d852323be272c5668a870692048c17383cf028e21bc46488bf1832084c5058b110d8a2892162c3f52e41046e0c4893907f20074013811b022a47d44c2841c8447062449c88010ffe0fe42478483084e10cc1628223201e107422e859b074e16ac55f858d0e362cec6ff8ff31c02454c32290151fee14ac2528fb5159a53f43af941a874f24e420e87ff100a21342918a730a762b344e58123074d088e16291f503121e141e2854304450f1637c91f503121a243c283a1127220041fc84431fd60f143a18097127210dc21a916d23be1c9c569861d1ad64002111c3a1127220045528a671542151c19f96fb0a5a26f445d8aa31092088a162c7a723ea24e43ff83f9083a20144268abf01e60b144c2c5452029213621884350e6e143a402c189127210741fc848f090616ac29b90148f4f062449c8801100a1e143d3854714d603dc55b48058ffe0fe420e8a7301e203dc162853b157d1e9e4db8a6901e226fa3c2c53923ed1e068b68a9f153a1fcc54946eb909a) (ReplayFast.packedGroup 6 0x286c510c665154d0b3e50d8f1b1c7210dc21a8743104e04c455787250e1a1dc453d8a21151a288c1678a5104b228da511c131155e1d0c71c8437086a1c94386877114f61b9c69a8a3705720e1482a4a219e36120c00e82d708420ef4057474b8e962ab441392ff02622aba3a5c22904461d2c5108131155e10348d54a218452088c78d87ef105a208440a8a8d155e2acc1a587110eba0f543a8896d12ee49848fe96710f9e1e043568a51055e27ec2de8aa30a5e26f431f99508e9b10345578131105a2a3415b8a5122aa408a201c4030c7f0e7c51b440d9c72120c410872d0d3218fc49c901315661fe4546840d27e10eee54d83bb152a19943a64a11886e2d22506c2e90e621c32504c397146127e63a1992693ef1dac39293ac93e72afc55d865f1571279eb1f87510e2a29a24eec3d5079e2a2a4edca47149628e44f88a3b13b30d2c48b463f886e10c434c863e8b4304442d04915922a2a624ebce390f41275613f8c0293a31d0c3a2859c93932a442d88a9e92c7258c51649b7864e0ccc20d49b18e4a404a4d7c10b135b1cbc2d049ab8e5e404a2d0c431086a168428749a7886e10d48bd8b270e8e269439691e0934b10dc21989130ca91ac657b86b115d5258e4b185b513dd264e19b832b1a892616572866315c1258e2d785b10f7a287a4a1c5af0b6a16c450687bd159d24de876864921f51f1e514865f14451c5e38b87c6923342bc80d90b3312e3f32489c491003a008c24480270866367430686ca921f29c45798abd068a5bb49068f6a919710dc21a82e927211f564dd8a6515362a443ea8a8e919328d41cd8a2e91771d0c3a28830916b2bcc56589c914e21f5455e488595e62bac32f8ae2909b10dc59248478386446a402d02921f63dd487b81b113e6200614682971ee91ffe19296388fab03d470547c7868a5824b1f47bd886a10cc09b85208f4f0d3c3a84785869e0d2454d478382621fbc5498a8f0b0e0c6c49b85ee8f031ac4ab747298e522a4456688dd14f91ca65da89bb137223744e54721823610d421981370a4217e4c02411b823604c454e41618262058457e471d8de61f9a2d9c5b315a11be61e7838908051a2621b843122150d6e2b5835a8c8f124ca8d42f79c3a0bda086c3e902190c6e3f9831a8c0709c4ab545cf859e305a1a1c343249517261d08bd68b3738745c1458d89421aa22b0c0671651151e0468ec88a770e7c64a417b8fe605ea29cc4bb1a61027e1ae809e88bb17d4c89445180865f82157c2c7055d1036412941c85e71c9417941eb897607aa098c77f02610fbe25093d8823b12c408e4077800201da1edc27728910f66259983e878b1214be643a78d8e51da1cac48529490d6e381845085f300e4af242f7809a53aa169c48728e50aa6259856085335a24bec421384f657aa0a3c13102362a740b08afd1c72051c57a4193886e10cc10d414787d21d142188029004610cc16b82cd05a61afc113814708e22aba0a3c01d00466062098c21312720aa4098900d03260b5c0a34193805200741098939055204c48069175108e49ac1a8820106460fa4cd082990d7e064c5148a4714ba29cc1599220853324e4154813122ea403410983e924d60c8ccd08847086e10cca37865d075e064e3fe8a210cc62b520a3c029003a008c01389ab0ffa269a098c2f70a8a04c41098161005200740138147139e0a642108a4b05f20f8c0c983b1084629dc4f6811306b203c49058a2c85f30584109814702620a6404b8a8b05f20f9458983950646070c15342f9949609645304147842604c415482f7028e0be4210835b074e0ebe5439199148d0e9e10982a905ee04c40a3842100520be41ad926b06a2007442382010a6e2cec50b9019074e198c52c43a7803a009c08c83a70cc629ba1d3c2b303be198c7e689c701ea2aea1cac1610426108c1ac8a2d06460aa457d8491090610cc35492250cc62bc214cc2d7135d083e4f889f304b227da0a3c84708620074011843305ae47e2098c2f7042605840118af707d214ac1ca873b15960e9c158814714e2064cab08a8513ce166c173854513920d3c09191e7141233042e786ad026202c4abd82a105a2296c513820f0531051e17b81470a8a27220a3c39505ee24e40b08af70a562b2c3a280971c72084c1f483c5083e35b41c087110e7610dc2188123075e22d445d82ad122614dc55e84d101ea258c27785af0f061f1c0a386f30c6e2b8a1e2c2a922ee084a1d7c90f21d50e9e109816105522bdc1f4917708450e561548af286b70fa43bb837f0762166a17bcaab0552084c49c82f7108e438a17bc2a905ee286c59d90ee85f349ac19183e933410bde15490e312710aa6109816106ba0aa417b8543156649ac16b89a485ef0aa4109835d02c20bdc20f83e90df10bde154854305ed07964a18a23142a079450842f78426058417c82a90bca084c3a1809707d238e46b691a50336069c0d095610f7a1c848dd8d590c462a9a154c2a91556152429e82a905ee47d453842f784260d740b082a915ee0fa420f838115b21c7455e89c90b0e243c07a88bb122614c4b128aca8553084c0b0848f0906007401382a905e20bdc56f82f90a9214f44e785a31586046407a85871f890bde1ae926b108e0b5c4d282d708620074011843323a10aa6109835d055205848fa8a768553084c241801d24d6))) (q (q (ReplayFast.packedGroup 6 0x123c2188029003a008c2448027086624e490085fd0f861dc42a1852b0bc62e9c808869908e2268c03a820505ca0c54b7a80eb06460cf43068da70776277417d89cb150e2b345768b9d05ce048c2f942fb8ff2199457442e5945a28a43fc8a1884230ae41598a4e83c72a6c15c8a288293006c218843308e2006c78d809300ea46942a280c30a8614dc2958e39029220941de80d3084105260a48a6514ee0844539414986ca009c00e811905ca0bec4b6896f12ea22dc424814903c603d44e789cb137608463fc89391042269a0f1cac3137e2a3c50e8ab50ebe1cf41ea8785024624e445f88210422269455d414983c61e140a4834502462ad20f1c9cf139626ec4da87f92bbe078c49c863713890d16391878506862e74548839714750bee21b84310f361c8c3ca878501ea0d1443888b705f6076cbb881e48f2b273c4e5879513751e6e55f875f2c7d0d163cd8a9b13762a441a28b9c8f372e443cd8b9d139e1e544e5479b95a22b343cac7f92c7d1e06218843308e11d8606984708ebf2b0c55f87f9151d18de3968437086200a400e86370c7a1ec49ef474d8e861c94966474b9f6629e45048a628df310dc218989e8c7f13a49db85ed1949030e3a2876b05e2006c78d848f090610c400e8027086611c4048863f1c724b344d581190186202c37487b51a6a471405781a9030e0fd40a8953a8dd33c6c06986e68187006c78d89a30c7e38e40618b268d5718348bd463f8e4a202435545f3842245f22e7c7430922120c014801d0046009c35393df040220441da844a859f173c54e82cf14c9173e2e78a75072e29222e7c39f119116f68af906a8b673c6c21882d50dba109437197888b4f066c941454d9496292451d89f111b228e22a0c33306523512086c329021910363718431055f00a400e82ae881328745148a1f145a27bc6288916880b287454782b714a50cfe0118027067e5e22201c72d14210f7e48a883712710e1e1c38adf0b66283a1c3c387140616c44ff43878b6a16f45624319876202ba18bcae7152a2b944e289e506960e842e042f1886e10d450642cf85e20e9446442af84021092085c48f021504be2488483086e10c45f6410f8e8a232c3bb8a3082171ccc2d340efa93a46fcbeb40c38e5a404a00dc2cf154a006c5468aab021603bc5568803069624e4087880b155e030c46d921d0a99030e014801d0046009c37c831722ae29ec1c083a113f61ddc1bd80c2821f2a3455280ef155a200c49c883315660f545528aad100624e41a58e391e3610dc21884350812236c90e8f6b15421cbc087812f0e9235143d0905505aa18dc511412f91ae498446d921d155a2a8c2d886e90ea1043e097810e81df2a3411180ef1565088e71c82ae82172aac71c801b059e088c08582af902226c408d410b859e006c5558223151a2a945568803069624e44058aaf06320e1c2a6897723fa042c4fd954d07020e6ca218a6682170b3c552801b151a2aac1118aad100624e44058aaf06320e1c1a584330a9a25d449e896f12661c442478483084e00a400e8023004e042c2d480c30b160e843ca85f30bde421c3af8761094e53fa085c12b1e36042cb1b8a1b056e0aba1c3caad155e2a341a58aa510062a842c38f6b12ea24f45528435086617bc2d7962e863315545468aa5155a200c49c880b155e10dc21a831907360e245338a7b0e6e477a18ccaa5155a2a34401893910162abc78d9549195227ec157c5cf14a1088e71c8a8d154a10dc2188ab30ff60f5449c80ef155a20cc1a58223055e26f42aa872f080a236c6a3921d1a8a1e9c3898637154d0abe5528ab30ff624e42478437086a12241578aa10a52176455185b120de391c3d042af86961fec7b5897723fa5542111caa5156603bc556834b0ff638e42478435091210cc087812f15423dac4b682ad04463624533838314f623942ef89fb12d62dfc551422380520074011802701860e7451b412f870200a400e8023004e26bca2180c30732299a087c4370052007421a8023004e15543978d470e1a1dc453d8383070e299c2d080c281df1fec49c881b155e18fc3fd893910362abc077899123fa262c499875d22d22a84aa983490a8226f2077d67102f616bc2d889fb0f7a2a8a00dc2cf003603bc08783e9101e461c71c90130e5e1c942aa410f80360b3c5528ab31556208c49c87f705e62ab2077c01b1e360b2c5288a3701de096453d401b955e04c400d88171555006e5578131059e006c50d812f021e2aa2097c12f155e04c41118ab3154a2a8c2d88aaf0eba04c43f78aad105e0d348aa854d14a225b41ef98e2825f2abc559875d02621fbc552812f1552088c556882f069a45542a68a5112da0f7c93087d102f616bc3de89fa844720a44d2412f955e04c4087c9a110522aaa00dcaaf15661d7409887ef059e2a941148359155638e44148223155a1c44087801b12da49843c0817b14a21e6c4fd401bac7e1e9c53389bd025e006a087caad0e2204c43f78aa30b620abc4c6921d12361534b1f87a7063246ac53389bd2ba65b6c0878aa0855f1d7409887ef1e361e04201964114a227ec35682ae859f0b3c555440387c216f4b7542cf8e96286c1678aad069a10343f7882d104220545468aaf15660f54388875112ee47f4a1f8aa70e9a100a206c74b14360b3c5568131155e10345104a23955a) (ReplayFast.packedGroup 6 0x27c08d87ef0e221e9c3a8834b137504363948785139623744dd410b814a2262084c0a5013e0f1c21d91bd120a132483581ff1fb62a2204fc0a51e3610dc2188029003a027c0cf814905ae006c17d81090e6618f4086820106a25b3c172810a82130ebc0148149055e04c400d82fb003a027c08496cf040e067c2478817091214942ec904d013e006c08496cf05f607921d7c149055e04c4414801b05f6027c2928817033e0eba084c2af02620524414801b013e14940cf82fb102e04241d7c3870dda067c24782af0262052440b84890036027c2198f1b0a4a176416b84370cb2195419a86d70386101a084c19f091e029424185a9021210c421982af0262052400d8f1b08e203340cf848f102e122404f85250bb20b5c899913b1f4a5b1487e4109833e0abc09881491052006c17d8029003a008c01386370b1627a4084834d8cca274a0a4c09f014a10dc218814916f247320a4c01b029214f404f42af813e02941578af9063314f400d42af814a027c00d831905f628ac15782c51e360bec16b8437086200a421a84330e6618f4238810d0a1e5f9c172d67f08350abe04f848f033e029424185a92d9e006c17d8a2b086e10c4280866515ce5e2431e419f813e14dc00d41618a9e05443de409f82c23c6c0cf809f102e0aba04fc161013e0d340cf8f1b05ca0b441acc40d02910d361f4835d1026107a172c09f02c20fa400e8023004e10cc939841b06460d64355409f833e0584052809f103204c41728af48633029457a414786322b044f5858915b9027e0b0819f013e204c40b87ef0702051c0a443198886267c4ef414788621b8c21281db121d027e1f480a512720b94806809f17a6051c38e42e59e360abe16b86e6833f02940cf821b9e36124424182d70d4d067e00d82fb02c2027c052819f102e2cec0988898833f02945bc4161814a3c6c0b0819f105620b400d89a3134a45ea0cfc01b1e3610c4219819f041f0244238419f886210cc23880a5091e27e471c8491041e067c96683190ef9067e052848f0906168c0cf821b041e043478d8161105e0b5c71c8491136e106c96683250efa46942478435091210cc0d48175055d086e78d8161105e0b5c247801d086a122401384330232086c1a882e4841f0294241819f003a083c1a8834d077202ba1a6cf1b02c220bc16b848f086a122421982e588360cc41f382af8bbe6152107cf1b014a05840cf882f05f610c439c820f019a0abc05287390de63c6c16b82fb0fde10cc36b968f05562e8c1d782e514de198c50a42e5814a3ec450b90552c7e25dc42582332dd9085e219906b1f9e60ac7f4420f814a067c0b0882f082a103c21980a50e72153c30986f11e360b5c17d8e390fde123c014801d0046122406683191a724a0caca863103365a3c1558227075e0cecbbe873b023e5c4410788df142e0d3410b82e513ce5d6c4bb8037007259b438b8a6285cb0aac402823308664344862947f1ec9067e05281610ea602943c082e506ba1d0c248848f021a106c18c877d033d0c66241801d06310b960698f1a84370074013929a829310dc219888504362c9a061c09305a2094a052c77f1e36123c24184310052007424480270866006c06181490a82029449c859d0dd6274497f841d0a7a109c71c847123ea081c04881e50e96046437497331a6a42e4835863f1f9d02962a08149018602941ef98bd05ca109c1ea879d1a8a0bc41c6874b20d50f560a480c30a8202941ef801b1e361e040498725005200741ea86cd04090f560a480c30a8202941ef842700363c6c3c0809305ca1be4b6881e50e960f52213c2eb0ee21d321eacf1b20e241ac7188f5f0eca034c82a42e58a82052405298bd086e10d44eb40a5a34a052400d848f086e109c014801d086a122471c82fb080602941df82050f621ecc3d081e5254a39b47348e6b1cce1564c4440a5803610c4219847100360bec201801d005246940a481890be6123c24480c3014a177c10288e51c621504172874b03ca410a052c01b029246940c485f31036007421a8023004e10cc1ea85a10a421ef419283350c1a0292376c63712c619764c286650cc22bb231bcad3121a2b6a052c01b08060bec2a08149018600a400e80a5040a5bd41dd9019072e29dc53585b513e902967188f1b01a610c437080a5050a1bb22d0c01b1c623c6c04891a50292030c2a78387135a06540e443d5803605248d281890be6206c837801b1e3602442018541234a052400e84350046009c21985a10a9e148419283350c1a38c40618f1b0922122431b82850daa0f5231bc01b05f600a400e82052dea079486e90cd316a3da22d0c72f0b42370c3b8874a8be70bec71c8f1b091e10c4014801d091210cc3d78d450d3211c419392a5040a0244b7a89f903ca13947348e6b18fe399a2a0d1a51e360ef42a085f31046589a2a0d1a5077a3c6c00d809305a20d64ccd84210a82106a2f9d1a5077a3c6c0a480c3003600a400e8e390c6e10844db881f1a8a666c2f9841b06a2080437c8b268c6f3c6c00d843108661d822f9cf1b01260f7c21b8433065e47c432e917a87ab034c37043459c72351219ec05d173105260a491a485f7268c78d42e5877e1cc418a96f5032a498a0a4c14905ca208440e801b086210cc23882e900363c6c04989a685cb0524398859f1e360efc00d85450186)) (q (ReplayFast.packedGroup 6 0x209c24485310bb211c43f7811f0246051456f8add158a23645014123814a027c08d84370866042c1118827021a123c218801b08e2122429885d9092238e43a18753259a1df408f81310292195436d8659041a55dc1c3810f0fde2b0c50e8a8f156a1014529873d068e048c7388c6a828b029404f811b086e10cc0858223104e043424784830b4610c400d8471091214c42ec84911c721d0c3a992cd0efa047c09881490caa1b6c3569577070e1d6c03a810f0fde05143e68a9f15fa28b45308587056e43f20a2c98d131e21cc49e814509d217ba0a4ca0715de2bc455d83cd15a904c6052801b086210cc0858531013e046c4138223091e11c424485d9092238e43a18753259a1df408f8387014a027c08d810b104e123c1118489003610cc29885d92112424c3248969214a240c36b86db24da428c090c3d720bd047e08480a50922120c0ba81c9011a1aa40e1410f85f6006a086c0a5013e046c0858827044604243f7801b0a9214c429e89cd1386273c4e289c1137e1c6c2c3831b0eba25f430e87908217042478d84310866006c17d84710122043c04f81090776006c17d810b013e029408d88331676047c00d8109021a14944f9410d813e1e1400d8431086611c403a8f1b01220434052811b106604c408481208263029404f811b0fde04c42e0897507020e241d08849176a48a453e89e113fe1ddc1bd410d82120294086411f80363c6c218843308e2024404f80a5023620cc27281610a9e01d408487ef02921e1408f89752e02048632e8a28823f24f442480a5013e046c3f784350866052c0a2811f024213a42908a030b5e17ba0a4c01b1e3610c4219847101220424087410b80363c6c218843308e2024417d81090216043e4e589c50cca26d2085c01b014a0bec084810b021b28ac1628af88217006c29b82fb0212042c55c8abf0cca2872085c09f0f0a3c6c00d82fb086210cc23880750122029408d88150a6e14ac2fd810b0356179408487ef0922120c014801d021e2a6c5728afb159a05245ce84e90d520814718861d021a44d20a4c75d10e224ccb828a46821f042404f83bb00360bec2958109021e287c3328ac6821f006c21884331e3611c40488537021e25bc45b955b0b9225b4156871b014a027c08d807505f604243f784d10246382c28a80eb09d205241a6831682933c6c00d82fb086210cc23880750122029404f811b102a14dc29585fb021606ac2fc85e5021212442418029003a1aa41028e3119ea07240868a6d03360c32086c431195a1874cae913c82170424085810d013e1e14052811b0fde04840a5887712ee043c55f8af915f62364566410f814a027c08d87ef2e0204c4560410d940a282c33289ee8217029404f811b0fde26fc4e589bb139e27044ec89b2821310c4084842532660424344801b086e10c431e87350e661c3cbbf84250c26029404f811b0fde3c6c00e8027086616cc17d86d708e25a3c16780750122046408588df021a0f0c1e593b1106614ac3ea822d0812276c08782b92eb600dc01c8fcc821f029404f811b0fde10cc20489db057242c449b81df14dd0436835810f042d042e8d281090d12006c78d8613014a027c08d8431084a10dc31e8733086611c404885f90e6a20cc0b08027003a046416786d7091e120ca1285b302160f0c1b38027003a046403a8f1b091e122421980cd033605240cf9799021a132401c89011e4e565c7e9419f88663cbc7f18ff128fe3fea0a4c433006e04340a4819f227e44a4a3f90f4833f029404f811b0fde13a45fd89fd203d052679f8bfb1f390436219975b095212942558f9882173c6c8358217006e0334bad84a909563e0a084c0a5013e046c78d8431086a10cc084801b0216052471c85b3021a11c42fc809113f220cc3ed87d92cee1b820a4c01b014a3c6c4d1849109061a9c206410d8216006c052809f023610cc17d840d0dae5a3c086801b1e3610cc052809f02360bec8d2840d0dae5a3c318843108e20334048810b021210cc46f8029003a0804052809f023616cc2478483284a184c21b8435004e40640a488330a9e05848ef85110a42061ca3c819f212e00a4219975b0992000401b890111da114c7fa967f2219067e21988df013e00a40cf975b0992000401b89012a6245cc0ff967f20d107fe2198fe123263cb20cfc805100208445094149814a027c08d85b30c26008c01385e5102a05241da81a10336112c0cf81ff1d1237f4c4b8e1283ff10ccbc88001006e54c46fc419f9d1a08647034149a0d64154bc8800120e610cca98975f1efd04beb14997b1201043680c809f014a401c086866314320e7c5154111957e161c57c410b814a027c08d87530d9a042c9f9410f806e5d6a085c0a50922123c04f810b04461d0c08d87531c724b343be843300361b3436b968f0052007478d89a30402150c29884890bb210c423885490eae04243f785cf076a033422881c9070e1534837810d214a19242199088821b027c0528aef073e2a5a085c0a5013e046c3a9812e821310c421b91cd0d0e1ccc2728613014a027c08d87ef1e3600a400e84350866006c29f89a308e214dc29e852500ea20cc41c8e390e8a2cec8ef86d7259a08043ad87d911be0424088850f0afa042c086810f14f226e4543839f17b50436052809f02361fbc7ed8797130621cc0864131814a) (ReplayFast.packedGroup 6 0x120c2478491013e025c00d80c30e86008c387810b1c720bec2a1881b10224b343be853d021a1a242d9802704010436011810d15ce1c7c560410d80461c6c38c8ab88217008c38780c30e86006c04f8097086239ec966810b15c61b343ce853d15ea1c6c55e410b8046030c00d871f0a7a2af2011c0c3013e025c0858023103e206c54c410b80460fe408780c3013e025c40d87430922120c21b84350d4a04543d0809f012e030c40d8491021e120c352880900363c6c21889a51226046c893810d0262024c085411b8186027c04b880910362694087801b1e3600a400e811b040a024c08581611489046e061809f012e206c0ba8a44822b027c218801d1cfe5f14adb8175147d043e0618725084e1d0c04f80970d9a1e740a682f10e95008e06187430036027c04b8491091e120c218802305d21cac966810f0a8620443be811b20fe1b744aa8689004f009c1da93f0804f123c061801b0a6214f42a4849105d21d0c39592cd0efa00740138ba5022a123c24485d9013e025c3f7843117420e1c2a6906f04e243a208dc0c30036152429e82fb0d0e18640618029003a009c1ab8205076a04545cf410f80460ba406187430e564b3408f809f0862420421b84330caa2bac32481228047030c00d809f1e3612442418431005200742448433021e008c3538619023646ec10480930216445478090c30d9e11ec893410f8186006c3c080750a62043a08dc0230219043e00d80c30a863c6c04f80970f020244218853d0922123c40884830b4612242ec82fb2f121a244cd86a903ca41fc5918175217a43042f38a3c8047030c3a1809f012e10dc00e8023004e10cc4d2860d0caa0cac3eb81488187006c0c9817b0296027c04b81ff106214ac21884330186120c248810f0d4214dc08d87472d1e1f5c966870f0a8a11c403a87ef119622d20ffc0c3021e027c04b843708661b5c32a4193818605ec0a5809f012e20e459d8832818705ec0a580c30036027c04b87ef1e3610c42198aed15de2a5c388834b08e21d4403a809112ea271c4249229176a281c3908ac882f7052c08780c3029a05ec54b819305d20bac53783831501064e061817b03262b54087809f012e1ea42478431091235148098749254a2bc456485b11cf9064e061817b013e025c4108aea82f7043c04f8097132621320a5c10f013e025c219814b1046264c0bd8193244a2c9a0bdc09f012e052c4118f1b02f60b448bd417b813e025c0a5810f0f6226dc1a2414b821e027c04b84910906052c40b86a68297006c78d84310866083c087809f012e10dc219814b0caa1b5c4d2414b8296043c34380c3013e025c3f78aed15de2bc44e38a6f0e221d743d3896f12661e4c1d28a40829710cc087821b0d0e030c04f80970fde10dc1a88b790dae20b432a8aed15de2bc44e38ad50e221d743d3896d12de4984499817b0f26281c1c097d2821f043c0ff801b0866030c17d809f012e10dc32a86db040e08340a58f17132d083604f843104e641fa103c09f0e9d07fe0618a4100360bec04f843120fe00a400e814b03fd058624884890d96027c218813102c1043e0878358822308dc76540c38186190c00d82fb2031030e061811083ff08140ba41e384fe42da0cfc281189905d604f827713110446321801b0cba0bec3e340c3813e025c248848f090610dc21880c30452052c0ba819f0d4e579c2d9823b03c60acc4168a5d15b65ff40ff863d0e661cd4a76811114e6077c85f41ff8922120c353809f012e205caf385b32f120d44740833f0835067e0618229080643fa0bac6630185058613c9106829b027c04b87b1086239cc73a8d448187190c00d809f012e1fbc78d8437086210cc0a580c31c720bec20185b30dae11c45158a2904763a040488711136a1e9c1a7896f116e24cc0a6863d0e661cd450e8a1501ea0e94b7d414d8d0e027c04b87ef086a5e24b3b875b0f260e041cf8a19029a44e2061c09f012e12442418437086210d424490ff0d4e64cc39687b103f6030cae089131a8a203c8ef874b1ce5030e04f80970f62264c00d8f1b1d02478c6a282eb063e030c3a5414b80363c6c4d1840c82931d4c9664147834e5b7a0a2c67101f61a320a1c3c3035104c63588a5a8247027c152411f813e025c3eb89128237027c2188e7a813f3c6c04f811b0126006a08dc7810035042e16398aa8213179ccae40a5894a6434a748454813f0424085801b013e150c593409f814a027c08d810b1176042421b8433107220d43a9810d0cb2195419587d7259904365718eef15d5042e0858319021e027c08582230e8638e408480a502361fbc3a992cd0eb6047c091810d15862ae450e8ac1151e277c38c83470289043604f810d023e048c013813d003a0454052811b0216209c0a38e390e86006c3a992cd0eb6123c11184890a62176424185a30fde050c38d813115222b444f08349028b0e845e6414395fa27ac4a180f31ffd04c6091811f1c72042c3a180a5013e046c00d843108661d4c966875b08e201d4298810d104e088c3f78131153e27243c1413186922ed44378871063624cc4f683a122d1048e052809f0236042c413811f028e10c4219801b08e201d4298810d0fde2a4c55b8add158a278c38d84d1074203cc27792310285047e0528491091e027c08582231c721d0c08d801b086210cc3a992cd0efa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6540324207a0ba410424d84a5085625a4481926d269625442af820720a908360a58161042e126c252842b1c960014017820d12d254b4481873f24da227410d821f04e625449a5883d23025224ac2855d0ab6157c3c6860105120b9c466421f913a3f144d48273269641b4ac2855706ce0da4a1880648437052c4b48903094a10ac8258fb924da1d94339895126963d1c64890430abe086c826420d842e392c017849b209e42747e489a912d241c4001890310f65a7c1064217894a085c82b986120c1085e10b84a50856392c019802f20fe3efc4b4890324da1d94339895126963d3464890670abe41f410dd67d00c9085e252909d20f641740e1896929b23d4a108ce4b029505860a594f5042205840a58075042e086c4b48e4b046e240c4828003005e248c43d885300fe087c33d838d238618cc0f780d51b3208646fb81750dae512a10fc13d1f7265a4283845120865a7c032421b8d0e01d41c690411c3e65e48e193b5031203542728c7f02ea417a10bc01b0cf612841c68e412096470c9f98633276a03546cc858d098646740ba86d709ee1dbc2bd819b270d08460a582172e52084482b4217842e086c0018033005e41147df93f312d265a40ca890320ce38a4032421b9c96037482b421781ba41ea0b0c14b02c200c423d8216843358c427284a10bc21aa40c494e082c30584250814b00ae0864017953120a249647e542198296015ca9882179c96418a108d60325f64fda107d7b300c905860a5805702c200cc0b6d5312101058606e9081314a415a0a5c161208e085c00d820f20ee08448438161208e08d40a5816d006261f48c58065166242247a784a7195508460b090470422085ea7b908a8423083c83b849b02c2411c11a814b02da00c471a838d27522cc45268f4f211256f46809628841f052c0b68161208e00c45f896031e9e23acb9780a11bc5052e0b6908d02963d3c0b0971b208d07fe14b8609266507960d581bf26ee01920b6c161208e4164118803102da41648458aff208d05ee37b857a82db006c0b6905902c2411c71a8075071a128412781e520ee07fc27f96310c5e18a48a1919d02f507fe0f2907702c2411c1188031181e07fc7a7420db29e0192105d87907fe4ab20ffc01b094246748438e35071a09bc6238c3f0dae423c2f68c430a6e17f4a51963083cb0584823823100ea10e4b018623328211c44748c7518e2210c36b86990cda423c3fe8c7882f70dbc7a7416d82c2411c82c8131211905860b0907703ca422c8d788e122e205ec03a84710066551cb318475094e12ac28e90891e9e0a8498580cf297e2d0c0d581bf031209640b6806483cb05ec0b09077006612848e180cf1e9e12ac02896af016e0a5c5f5908c83331554085855282f7006c0b09077006638d403a838d02f612848e180d5033246740f289030992129c844918b072a421cc3c908e83cb155c33d93f30312128449188e3087e184c352858d0dae1dfc2cc908f210e17b42c94199a0b208dc0b09077006610a47198e2f0a3a4234264975b2b02240c48489050c42185444e88b110a6441403e800b00a60154146867704da23d41608769079e134c1a4820a82f7422c0b0907720b2070c3b28f4e82c305ec8458199211a058482c82372a6a07944828fc110a600bc03e800b03fd081ebd3806483ff09cc58b419982c241640bd908b03fe421c27f96bf033258c20ffc17b2116058482c823703ca3f040178273093601347198e2f03fe133426498790bca01e484783810bc25e9c0c48065041a49b48c086132c5222a484487db040d08360178851115a01fc03e82bd058604fc0a0805505121902103d26d10f6460492d86130356113429285dc83ff09cc33989031212241493688b110a625449ab82bd058601fc03e8289069258b20f2d08b093626a49d5819980f2184c0c9cb41099105ee0b090591c6a01d41c691c30b3618cc9da8f4127e6035484384e5031231fc84484c102ea1474846828d2a6a19dc484895f2faa1adc32187c9273a141427b85370a4a55a45dd417580364fcc9da86330b36126c026867b32b63a442c6839527362edc0eb820882c32cc47a78161260e42320b0c1611f8200bc5988f4f0956126c9f881892e8a013471a8e331c5e0e349fc908b0ce656ec264968d2a860a4c1488903120208e409f926d1182236c0ba908709fe55f4a9280650bea459c844417590f649b4158895120d2100466a80650abe4bb49a5825914860b5c519416196623d3c255849b27e2068c4d493ab210e41a4319908b029b1324481926d12a1052e02f814b019e19dc0a690472e8a470c83b92b12115053602f814b03a608d459894b120ed052e02f84a91662033c83b867708520534823827704ea422c83484a12ac64724b2f819b0296421a0a6c4292706470c8e0908b093e09e484390692b42066c0a5cfc126ca01920a4c08d17523b5a098c28d0462048e1378502823f081410181d70e6e1c3208dd1c5106d04566868d210ff2348a087d36125f104362bc92e882171ccc43c40c38066110204fd0e903863de204bc01b033215bc07093fb28da4ad48ac849f008650b42d494cd0b9a33d4c9481ce8053006c10f82250055009e00d8965329a1fa2011c06d2abe12f4142892908cd00763a082e70ece1f3c4c5898d07f6246c2ff8515089e196200dc01d0052) (q (ReplayFast.packedGroup 6 0x41fa091c28d0245095e215825705ca0b9c830905704b6022482f988532190b9e33b842b2a6a3244481889d295e5af42af904d30360192172d05d20965af448584c884af095c93a908085bb3b1c76b8ed523861324762890305af2274b5e42af8a3a03740668ec71dae0abcc978ecb01ba3b54766822305ae3b442c08ec52d7e3b2414686712a6a538c481926d113a4b7cc2742d7893610ac16b8ec512d2240c480926d3096254403297a71d910b5e14696bd2f4222742ab855f0ab2019476981bf09825b0a157c0dd019a3b1c76b8ecd0a3a0abc76282cf84de1602157c42b019a377c1c680450cee0abc765859b276a3b4464895351da6240c26094af0aae603a157c67708561324481889d295e0abc7688bc92afa3b24160c60300c90abe471855f2b464edc0328ed32e563aa2156c4e12ced053ebf9814e8507184c9b7425b894202ac00b80432cea63a4c244257a0a2470c85442178e8e630a0eec49f0a19058e25f85690bea565a03dc0311206240448288e310a610fc21e807d03ba01ea0b0c18b02d5052e13a81fe81bb037401894f3029504ee0188bf0823f09d40a740eda152017ca3d8f5681bb058410b80dd009a126c0578b310296015c252842b01da25a4481926d0276047cb5f957d26de068c032861303f256ec616867326961a340b1827904ae53c400a41f984763d2a09dc14b01da54b40b080dd166219142528969120223b4ac1890324da1cfc215813b2b7630b41ee812703f2184c339934b12a2324434584d50aba157c3c68065036a33544468e210ddd07e60a58969120649b424d816105621294215807511524d2c4a8855f058a036209dd26d269625442af82c51e95047e00d814b02c2085c06e849b1662047c07684a512d2240447695830a22240c936805708560e347208f532b7630b4339934b0aae16e484d84bf092a664434182b72652184c27b864d09c61a347e280d704ae00bc00a40ed81ba085c0b08b31023e4fe47ab804d093602bc0c49745029654b44b495330c86240c480828510f645cc476949b03560abc31a80ed213a5afcabe81a300ca3f2406d925f09fe428c2fa8979289d03b605781f912d224048b9949b035654cc14299a70a22240ca9680af00ae129421582ad04b63f24017968b2a8608a4331813d05b60d041f48201004a074401081d502760054c9180ed06ba349212dc1891352065464c806531a64c8412d8cbc83f3669c4b4890122e6526c093890510a6240c4919533052654b43258e491c9a0624158805708561b6c16b90ab0bda0b047e4802f2d16550c331823903f20c7445388d7123a0a0c16784011bd6640c27942cf998a331c2a1990a8507095c141807b1bd50b060c489a9032a41c4032878b2b490abe06e8161042e047c9fc8e4f009a126c05781890296015c252838d2c624dbc15b84e509ee42742828c7f25ca428cab484570fbe4e6a08fc14b042e037415782c100ae12942158969120649b4a98811f0c2619cc167868d213e09e4b5f9072859f49b44a8934b20e6157c162ccd500c9047e0a5816101ba085c598804d093602bc15782c100ae54c47ac8c2d035656ec72b84a512d2240447695830a2254b40c4838d115258c49d5936f056e139427b853d1f96427c0178c7f2d16429471282290cc2198c2ee8259023e1ddc6a142c180ae0acea9890a8855f058410b80dd029618cc9b793b50c66015c1c689691206248ca988e57213e0bdc9ce82190dba576210bc0dd02c2052c252842b055e0acc7a3821712d230b4cd3890324da14440d5904f0ce64d2c2ab85b9209a12fc2ed85e30fb6414c15b86130d161e1c2fa904a856f22a429b9630842f011c24d8e1b071a1b649d49283149a06248268217041a412a10bc04725060624c3e8c05042d0ace06e8b3102c10abe02b953120a10ab602b917311da57d4b589652845b1f6c6be4207a86a369206ec14b040e08b406e907f208a5afca8790671f7e00bc13c8e24845b081c0b0822d02950a9615080cf09860b72116c22d094a10ac4b48903120249b4476958301ba41ec83f89510ce64d2c64890670ab6157c032819b297e3d34add8c2d0526049c0da88891236144a116c4a5209e6184822420d8ab258a42f38d9e840f006c25081610296015c103950f01ba41147df91c1008a4fcc067957d03123d3403280db182641f48c5816c840f12840b0814b00ae12942158075040e4704067847101ba41ec7a695312a6654b484082850c8619ec36c86cf19a612fc12d8c9120f9081e06e904482c3052ca7a820d02960584103822d20ae4104b5f905520c20a264b4890324da4dbc309823b8ce609e4346422da71e4182106c14b2e52052c0b0820712d2240c484926d113a22c411696bf046e392c002802f2a1e3f241068fbc845b052c0b08e4b005e0896a878fb8844709cc601420d84e620f4ac283890585081e0b0814b040e083423d90630036037482b8e1f071a462c82f8223099a17ac83286d7294d088e02b8b3f1209087e11a8ce684230ffc161420d840e5ca40a5420782c2052c1068e1f208201142cd950f2afa415c1038fbb00ca036c02b84a5085625a4b45975b120608a43099500841b05840a5820d042e00bc1084217842e166ca878df6842f3ee40d185e0841b392c103c033005e543c7df4161829653d40a58161042e083410390608437) (ReplayFast.packedGroup 6 0x349e943178292147419f806485070c5c84341e980764a0c0cd8065031265a4250814903d256541a6855f050641dc7a78fc1211e12ac18f85ed29f10a0eb628f4d1e4a631c7ad41e9b2d2052428e828303d241dc5aa8fc0863f13a4214892311c623d42ca93270cde52da0f4c14932d2029428e81e885ef46cca57885a83d30c7c26440a58a3a3d345aa8f248007052406a800303d241640528263a0c2417417b9054814b006c82e81491e92416402e905509420294a98906327fe417c9c5935d04c63eea052c01b094241740a48f4920b2017482b83190cf64ffc044905f32ba643405299870356240432193b722e63eec8bc97cf2a120a148e2952e863341640a4831883d307a41cc839b8eca5b14845439982923d3c18e8f5286af41dc1a5cbff21150c767a582f71ead0b9e1a5831d1c5e423483482e7210d0c7618e834b82923d3c7a98f4b1eb23d5c2eb985285cf0d2c84541e98036000c0a480d509420d5c33d93ff074a07a483490871e9e42242f396291206242449188b10732411c13d82332d5507a600d814909424ffc1d296c50cf63d4c7a58f550ab2179c4b489031212248c44888b107323d1c17381e8873318cc10c41e98cf608cc10582c31eb61b5c1f7861303d20e641cd8592874b006c25093ff074a5b1483b9069076a42221ddc18919450ee62748590876b421c25596291206240444e88e322e65eac0ca80e1051609c44bd95cd001606acc5d8264875f419c9db8fbc874b05247a98f4d1eaa58a448188e3276e3c940ca93f31e8e00e421e84e50743055c228435786ae14740a48f4f30223d621abc31d211a0d5c834437b9206240444e917328750d5ea9a83479206240444e91732326002c33c431d82920c7218fc9031202238c8b991b321024edc7e5431d9b7a0c7a141c51d0506421a001c14901aa019418e800306ae0d1c82c842b20c2417482a84a530190d1e1ab806502920dec2af83a120d20d1c84543a180ca5b142af8f4b1eae0d1e0c7834686af01940a4835720b23d2482e90550abe063c17890650636022482f95ff06b3459c480435780ca05241bd835706b241a21c3ca4d21110d5eb62849b12d2240c43d80652de64c749c58f2480070c740328149000641647a4905d20aa10ac252855f031e042482f82f120ca0c6c23f9060863719ec1ab42f18f1617b497995fe80070524001837b0636422c03281491e9e12ac1789068863701942af84a5070e0174111935105162604c69831b20e10e7e3c7861d30de13221c3c4a50856157c7a5980b1ead0dee0a4834d869a421a001c31d00ca05240019069210e0d667a784ab0992240c480887b22e65a12001c34d2d8a000a1abc6d702390d3e2af85e72786328442d410983620422001c4a50cf612840328f4b1e9a063cb7982710992240c43d88d12d3e0eac0018f5b2eb61b5c9d1434d894a2ccc7a9434bb0a609fc07d434784fe1e3c2378692863b14740328149063a0cfc8469069210e0d1633b828d04e2466c2af847931210cfe21583170abe61ec18fd6c51eb10c7628e905920c63d2482e842b0cee51ec2af94ce8637216c43d889d2d3e003e00782648633418cae48f48862f3d4ca3f909e84af3d2c12b907285f74dc499542e79e9609ec7a342839ea6427c12bd6af2365052606e8257011a0524067972f002e0a0cc1d8ed08507037412b808d019e0524b9780172df23b5498581ab1d9a0a0c76481b71662029c7548ecb0336083a141c673094a10acc068065037e3b4cb91894912a1095e12b91b705cd097e2728c7e84af03740668ecd094a0b9c12f838d04ae377c1748ed51d8e1324481926d05064602174c01b0936300212fc0dd019a3b34252842b05ce011c24d825709863b4412f806505d23b24bd3819b1d8a4a0c76a8673099232444818ed3113a15d40df83da85d303740668ecd1da20ba476a82f78bae2542174c01b01ba095c17380cd1d9a097c0328ed11bbe011c24d838d233a4ffc2bb85791da651849d5844d1d52098e272819118fd097e76382e91da2157c252842b04be61cc76a425f9da2157c252842b008e65a4aca92831d525eb40c484cb120624245fb94fd10f622c4272931d276a098c12f8e231d890ba67638ec91da2063c252842b098609c4c0683691daa19ec4b48903120221ec46888ed2dce5a7c1d5828500123b6422a86d727b50b9e174949105cd04b600d96830986524c030803b27824a5c8e1918b03960c940968e5c85cf095c1749579050a4f040d5803b05ce5be40e1907f20ee415c83d82730ce610ac2528c9120fa606c032855f2906230ca7e89490b161a3a178c27305b90ba617380dd1d8e3b2c0e191c323123b12173c01b04ae03741c680cd1d8e377c7668ecb094a070c250867b233a0b9c2b5856d24ea3b149f996770b321632173c0dd019a3b3476584a51da20ba403282e71da265a4aca8ea92f5a625a174c01b09424ffc76996291206238c9db8ea9032a4fcc93a8ec485cf006c06e80cd1d9209c4250919d00ca0da42388cb905cb1dec1be42af8ab2179c2c94257855e46dc12b42dd88f2603212bc2570d0e070c83b90572102034613980d084b766745fb4257855e46dc157851d01ba095ca4882dc84af0abc28e80dd04ae3b3482c908d211641dc84391c30852411cbd0855f0ab20194c0d908884af0b7412b91c3328a))) (q (ReplayFast.packedGroup 6 0x3b1a052c003236e083425580d10076000cb7c816d0006034401d96f9041a02940db82950156066c240848500ca03b42af810904c641fa084c10905060b9a076c4ab20f642746e58fc4814b000c068820d04ae0294833803b2df20d2c83f40a58006034410680a501da0a2401d8257023a12ac0558e0f0902121417b814d20de668c7de42f789562ff40a683ae8513000c068820d014a03b412b811d00ca0a0e2af8263885612acc4d411d8076047401d96f90156383c24084851f920b9ccc393b6823b5be4838806517f2157c08482f1214642ac36d811d090e02aa12bc03b2df241ec8368257213903b600180d100760294b7c820d095603b40b6d077211605b40db828282db000c068803b2df2422c843820d0956053483440ed80765be402e826301da06dc14a80ab03361204242816d00ca10ac08482e7056642941448fca85cf3f24851828997fa4eda076c03b2df2098c076906720fe0cfc84040ed80765be4131828901da572412b907281db03b442d88e3276e383c7e4428980765be4131842b0956019414482b3301a41ca159ce152a690a2602e82b284c7572484f40a58512098c052907721160834068803b0006029c25581a10507372c7e040a584c6029410680d105ee0a0c82b426385120834255826320b241dc8349087211627541cf426385120bdc13140a581a20b9c052831885cf0a24173831885ef5b1410642898006034401d96f8841b000c8db81491e9e1294068803b00063d34b7c8f57041a06dc6e58f24841b3d4c01d96f906390346001814901ba3b348db8e931da2572476b84ab1d965b1476380d1036e07a65aa8ea881a33b2418b82f71da9000e0a480dd0006034c7498ecd041a0344b5f81a717923b142f0802d1d960a240f487ab1da90a2676b99371daa1eeca3e990e81a3000c06980dd02923a4c766820d1d92034412d8ecb069a0a2476a40e7893e067407393fc869b011c764849f30fa4fe433d86d92dba543c0328ec5271a475c754836905ea0c54684425b83d2095c76a41e9893e1b649d4950f03d2184cc0a8ea881a3000c06980dd01a1083606e800301a63b340a48e931da2083421584ab069a3b541a78ecb19aa096c032434f869a3b5433984ab0c3a598c6168c93006e06ac2ab855f1d5263c4032434d885601742558ddf071a1284cb48ea9069a3b5c36c93a90c260d5c7658cd50bc229340328189069e3b4a1abc1e9264d0d36a3d885b11c652bc2af806519aa4edc765420d8006034c06e8ed102923a4c764820d1daa0d2e255814c867f51ec9378950862f095c764420d8006034c06e8ed11d9a10ac0a48e930956377c1c684a1062e17840c495c91dae1b649d48a4d041a3b4a18bc00301a603747688ecd02923b2c17b80d181a23b5a17bc4a11d261b649d4861303d24edc21f8ea9005a336494180650312157c08482f11da60c6c76c41e998d2661c76940d18006034c06e8ecd0292572474940038292035401d8003179203440a4800301aa07a495c905683d3034482a81491e92416400181e920c2034412b9058858b5f2c1e2879f247e169212bc67304f225a4481926d235907a682a801b0d0e07a4cbc8189033a0194ae490632316417c8b3998483d3006c02e827503fe418c8c599a520bd0346001814901aa00ec5e480d081f70a3caa040d18006052406a92b90006034483b80fb02923d3c834834b003609c40a48f4f051612ac24f918b2112003c032819d0ade4fcc8238f9b211e17ac65392ab0995003e1b4856303624fb442d887b113a003c0b840fb81a241dc001814901aa05247a7908d095610a48348e331c5e00ec07d81af84e219dc1478603114646c444e8861118a22ac4ab948f23264fb42b382bf2d821adc0d796d907fe5992068d6c50292035400181e91e9a034400d84a501aa00ec8c58f5530563d1c9f9950f2afa06242648f2500ca240c2b1887b2de64bb20f4d6c502923d6425284c91206227412b803b0c0603eeabe80648007052406a800301f641647a4905d0856129418c81e920c2096c14182c520ad0a0e0f4906120ba0a0c0328673094a10ac4b48c911206240482f88e322e615d49db949b289a3eea141c1e920c24174252842b0abe042482f87ab208219cc9a5936510b6240c7dd949b30f226a40d59065090a137a0f4d05d1c3e00ec1c69969250656547dd819b20ca01942f6916f20be625c19f905681f7000c0a480d503d203ec1cd849b02923d3c7a98f5705060194bd38f470c3e181a141cf57094a10ac12dc55f313503ee07d83572d8a03ee0a48f4f1e9a0346c0b8f56814b07a428e80a501a203ec846908b29ba57ca07dc2c504b6034428e855f05ee157c02e9351215103460a48f4f1eb203447ab40a583d2096c0a480a52d8a38bc846908b051e0a0c0cd82ab0446663c07d984f0b162f0a141d08d20ee10a414780650abe2db443188a529b5029628e81491eb23d347ab80a50ce213240d0983512063d1c44e88e330120a34002948c84b7052414141e9807605241c692830312066c03281e9062e19ecaca834d04b638d47a7908f095617b426589031202248c8b383870431096e2af96c5094a3d6c2f6825a869b00ec0a4838d210e39047a990a1130e13342f5909b067f11bc63d431780764a0c0cd8065029214741418317211a05247a7855f2a6a240c48091732326) (q (ReplayFast.packedGroup 6 0x130c2279595056e5704352953d1afa18fc1a687e91c72293215bce390942662410a804d049e011c2d392832b2a0e9c247842b0c32015c3258c3f073e1a641de9631056e30f429e8c431892200c84c439faf1e312c309844518820e7c621858721963fdc6409034873f19ec2fe8543149a0e7c6248b031d1d18662478ece870b11c41c246098c963b3a303c60f0c0300ac1c3c4e101d1040e0819090842b1284247844f331211c410a8385849e30fc32586091df646247714215891e181c30040ab89d2563c9db407d80fa02ac129848f089e023459883d5070e113c59882a1011a033c98594bf08e256845a18ba116a102ae03e80ab091e08541c285e1034241c487c827b219d0e1610a848f093626a460390f8842b123c0f7996920d609c413a90b0815701f424780ab1f4201f4055848f32d2186a055c48f108e123c227867b0942010ccb49989250602ac0ca861920d611c402b8655042a093c32586370c261aa435291d70dae589c62c838518c1192e11b823521610856250804332d24a0ccc4867b0986192c2c686a5069a1b5c49792012212080c08082152395195613890e48c97184c31b8645846e416a205c3a7003635c203ec17500f90e1e21280cf08e2446c867862316b905d60ba8253891e3d420bac48f07aa425203ec17500fa094c1c3848f08150e1e02b848f08560e1c02390b11fc608d4018918d03a609d4428801520d6036c2d39028870f09bc247904884a701f40ba848f04a63dd4247826f1ec9094e1c382530c110e1e24d99891e25094e24c825280fb05d4247807d070d18de01994ad087d01f602b848f20b608dc03e826f219501f631b802f00fa214447193b704de42f231bc26f1fa90e1e1c38f851eea46247b243878c120e1c7898e3122350e1e2508253b31209bc7714175870e01d431b92c100ea123c0268c0321f1013624d85e10986013470e8633276a19ec9c68d9927aa163426c86d7069a1f045db97a7040608242bd81d502ea0c9c12946378c6e0e1a320c4e901a118fe1979225247118de2478607a122123c303905a8c53128433d93f30dae579c3ce95952b821a94b3b85770351181e02b848f20f24e842748fc2870f123c30383871d3a3e8430d85e1236e3d04319867b012654642c64387809a0e1c30c86211e26379c0ba849b0c664ed433d938d0b4e0e9c2c684f732de2f8a310c0cd236d186e3068f748c331824306c27120d5182687c850d1de1181e24786011ea10e1e1c38df48c03123c767848f328a41e22ffd1cd317d17ce1ba877c8bdf13dc22345dfb17e59fa2ebc79f284908ee30e823a8b9f19ec36b86ca8b9b17e44fc854f0eae50d22e4c78d0c361a2a20dc49d0dae106a2e2d597109e17da2e0c5e7318116e62af987688ab19fc22a45b38cfa55a22d8c6772fe116961cd90b28b431b5cb244427884e3ea22cec01927f5047606d811c8b3719ec5f041e381a647020cfc19f03c516662ac85e725e658a22c5cf61276e3c9a0f3c23303cd16260c5847e8b033bac13a85468acf3d74c988f7a8a9b145c20645418cf664941d3453f8d4a1aa43d886e48a3b210423e96868a27151c74c41e7806a064413d82f503ce09ec17a935a86b30d64b14450d80760334b7c40a9835202a2281c18b01b6074c1b4883f10fa4bb2280c4711639047602e811c89e757b497644ef9302074cba744df91c24eda26ac1a10bc1134e13a9868892b06841e54491a0e25a7c7a2411783425684182808f022d120e30e843b24da120a247c44f00051226c0384c8890719ccba8934a845b12fc1164479863610cc3e044579de646247724433897e10ca22ac57304b5114e7758b631df1113689190d916c6443a221c66f281510de022819501c250c40aa946d06ce018cac281d1005510d62ba98e4886715cc341825a88633ca40cd9382884f023478c441d8942126c890433986720ccc0e392a8883719ec9dd440d893e15a42fa97ed289e4de48c1412d819a04b20a3c49f028d102624f85690982096a203c3390666071cc41440592c24afa201d60d3275100648188e307dd0fee3da94c287df1eec5e481a7005a643a1efc0d303360a521eec28130a1085e150821687b70654070946d06390f5e25f834d079d0f5625080cf279d0f3e25f95c1232a096a115c45104560d54b7a43c58db20f121e6c18b00c90f163d2953c8037006c74843b580361a5a09ac01b02690ebe00d94108273006c09c43ad803652e210ac01b04290e9e00d919c874b006c9ff439f803617121cdc01b23150e6600d942a870f006cbe4435780364f5a1a7c01b25190d3600d876e867f006ca9b431d803650b218cc01b28890c5e00d83a685ef006ca0742e78036463a144c01b27d50a0e00d86bc84c7006c8ad425b80361252015c01b0055095e2378f40841b512c850416589d256020a7c27526650526b40992a81db5ce4ac240dd8ce609d40a740d1ab1e10ea052c3ad16cd000e001814901ba029406880ed25723b32076c04729020194b7c849f2382456495c84a508563a4c7548ec51daa01740b240d1814a000c0689159029203740768ecd20ee3d3c7e09469095600dcb31908a81db558c24f91c101da3a4c7658ec91d8a017412d814b1dad05b67df907d01b60476ad793c282130a2c00740d1814a127c00180d101db00ec05540d1829203747498ecd2d8a) (ReplayFast.packedGroup 6 0xdc436946558cf64bdc25d864b8c361aa41a6851c88f311e42d544ef8cf6128497b803b0976192c32e865488f3521401d865925060624aca847900ca198483e84ef21051986cb4867b09424bdc01d84bb00ce11ac303d30903d6181a32cd4850cb1197625d846b08be31ea32cc47900ca195483d8bf506b241f232ac67b09424bdc01d84bb00ce11ac98481eb29ae181e28f860688f319ec25092f728d20e3425d83a50c9641ec822905708f241f2325d74308d6117ca32463f80ce49322fbc0390bed00f601e82be8c1f514423345f7aeda4e522d5c00f0b0f000c84245418076169a28ec5870af613744a04501a64e249c1dc44ef895617ac8b395ee88f308ccb1483ab921222c413796aa872b129c2558f9485db0a2c1b482ec869f17a42ac958885db09c40c783ab315a233a174c67b097e0e5412d42538de264d210ac78b25e654a2096c34d2401005601a81d306d209d428180db0a39003e33d848f002a1b6471c946907aa12849d496dd0e5a04b4022862b001e2f241eb950f331a41ac10a8f50825b005425083d528d21b64247842b0cf6003cb65950f067e663483582151eca3a747cf8f2f1e7e00c402b812c842b123c08e412d8ac6140a08ec0651d9e424c0b08fc2802b0054022800f2afa019400a8085091e38f408e4085808a470c1768df5010a0d3a08ec01527e6003c0228bc92ea6123c05e906b2a1e19ec250833f031204747a883a72cce150208ec48f042a43dc08e8fe2802b003c247849d002a04b42b783a71ea1073624e83150e6e1ed42d5412d891e416c2479049025a123c22781cd1792011c127860908e2385a0e6c49d091e0054096867b067e094c1d3856d089e41ac1be827b09de00c411885010346010c0e6824f08f2384c17485f720622144448888a88f3113c1b48e3d05d211e2280c065089e123c09680150cf6127419f825320d613bc02b8031074e155c21585031f8513be24e83a70ada0df48358de71bca3af41748369049e182423cc47118b1094e2158e9d1e7e3e7c06a80570062158c5bb915920d6140c797412d802a123c0968f50849b03540564015891e416c058848f089e093400a824f0c12067406a93370a0100562b7849d091e4ae4a01803b033a169c7cd906b04e200543254213a32e084a00ac48f002a00e401a8fec802b017421582532936216c0e9828b002a572c06b950484a7017421581ab23b2035c277424d893a19ec19f848f049a182412780b10392035458583710c1d093624e867b067e123c849848f049a094c1cfcb9b20d5094e13d9048849b2e6c247906b091e0934084901e843737f46fd870c8143491c359404d88660f3a007c21b04a6028471c804d089e0e7c0f7800f0db2336423c848f0c1e4124258848f1d9e664c032460f891e424a23cc499275619ec25f95c11afa1f7c3269460873f094ca0a80a084a7028471c804d001e51a424c82532752123c7e18e3d00ca45bc526909284a74fe424c848f19aa4ea48358613091e3b3c7e19049005e4fdc11a82f510a222440e981ec815706c417d40a1889e02ac23880a1001e0134058848f094265a466c93a92dba1cb423c81c92126019483591d7184d02aea34800e8143003c026946904a6123c25093a92dba1dfc396847920f20284b228fc3015615648494253891e094c83c80a1891e0e7c9db88eb01423b3c9fb9048873f3f5409d8eae84a71b6433d848f094201149f985a72dba41e40c4877f04a63f0a18dc4990cf64e3435286a90dae0e7a007c48f20b6003c18d804c8c1b0354b7c431b891e4124119805d096218fa007c00f009a02c415891c304ae0352007c00f091e41e4247817884a7123c12980ab097e40da007c00f0437123c848400f8c1a4fcc026848f0c1e0c6caca906b00ba12c4247897b0516216c471907921264edc007821b1f851836247860f2b2a1832307c04d0562183c026805d0962123ccb4897b10b6238c83c93b71f850136343804c8c7f0a2c31f464b891e434c1ff82148c1f123c307463f84de5aca30dd77f0a9518665f982b91ac6623c6b2460fa0d602f410ac2710429161e2bd860f09c200aa2a5d96f0af61bdc31e44fd81c603842bd44dfb2de096a15fc0e10055094e9ee84de849b08cc02e84b12d69085602e84b112f60a2c43088b1057d05eec7686ce82eb0d340bd87c0809b0134129407da8ca096a026c04d091e4252026c07d009a0f54cb484a1074e05d433d84c3091e113c8358215049e182412693ab070a1b5c6be91c50fb61dd436b99690086128494195e718760654406880f101215ec61e84fd09ba0e0c61c992106aa153a1c2c421187a02f605e906a849b123c0ba8215089e0e1210ac4a1074e010c2619579257a524c066960b05465ae4a0a8061091e055ca598229049a0c941b081cb0b8e174c2a781730056074410a82b7a1ca52c48584215a0f205e68c4904882eb19ec261848f089e0124250996923860e9c06681ef1bd211c40ba95c10d4a54f4318862b1afa0d343e0870d13ee203426c84dd0a9505d683586d72c4e330c05ed85f20b501360ba807d042a0adc0268179089e02f21cfc34d0f8102f6261867b2b8212841d385e1236e1a940d49465065653bc91280bd0d9d05e625083a7091e41ac33d86d7008e4e342f08315084206a42bc81790f8232d2026c62100990ade10a84a10cf6)))) (q (q (ReplayFast.packedGroup 6 0x6c1c681790606115c22dc0470c1a0c56234806d008e169c25093ef32d20c5222bc45720f62c2484d4457803656540bc85fd2b2a512c1c68303049e115c11a8c4304de415a22bd595289600c4c9e430389424fbc25d95950cf61b641e293a92dba5704c7087b70c9e18f49e3870d008e1364151845b2c790936250867b097e096c21986d92b821b8a00dc00306060934269801b09760e3433d8f310cc90be636b859a8037093428d894102f2134c00d830309420e9437c824f27de155c17284570da613bc37c80d5084209ec1198b1904162c6c782838305f113be75c8e9706cb41940c782f086070934b92817909a6006c1268ec908ae0e3402681790976617432186eb04f608cc10584ef1e09013636b804c81bf142406f833b0eaa0c0c0ac854f2fca0d92375c1791d8d05d636b8174849b0934269817925821baa22bc4571df91be674c99431de91bb603686ec849b01b425093ef049a1bac02384690d360c52376d6bb0a56119a126d7b709760e34250867b049a1bae0bc801b043f3b4476585f71da5009e0ca821e803705e425084d3004e006c37580d5035202b2375c17909a6006c374c0430c191b8e174826a8b3712ec33d95c109424fbc2b884330b361f6c3658d9d0c9e0a9c38683e50f5220c43938be88da7166c92386748d67225443480768c0f4fbc23483158976181a054c0d50151081ec0097b70976194c36082068037006c01383150d5f06a42f0451d88d2584218ac69b00350a8e25d851c803705e42698027049e12ec151801b062a6004c2e81a923a6190c36082350b9e4a245fa45cf975a2ebc12c8baa80370a8c36b817909a612849f7824f2f6e12ec1c68421062a600400d857130ba194c32786c1040e1c3418181590eaa0d922a5c06d0976557c4ca86c12f810c5615186d709424fbc01384bb0cf6186c0ba86a8854712849f78027071a19ec15184a127de186ca8a42a380360134135c6a524365ef2026c4a1097619ec3ed85cf0c9e01343d48be90e4e2fba013c17909a6009c9608027094212ec1c6867b2f6e093603e937a84575e44bad85e70bda12ac7d7402782f2134c013824f0dae12849f785750456093210fd7b700da12ec10f93c72cd6566c299852508a109362fe8421046a152c63184f1210508ae01386d709424fbc2ba80310456184cbc8975b28964a8a115c4a127de15d401386d70bfa134c2108179049e15e4018978f24024e1c115824d32ea09ac3118c6518aa320c1cb991c84d717f41358c39323a0bd46c2424da89664f210fc5790aea13f402193e701ca5144a2d40d19f0e0dbc8734027804e128426980d1031205e41264027894219ec10f80270e5a1a9a013c06d02f2134c25093ef097619ecae0838d043e093c2ba93c70c0a59acacd92390d9e1b2c29285330a3e009c2988451287a0c541b2880f0d4d087e250951527dd034625d867b2b8212849f785790aea134c2ab838d02f21a94bde86130e5a1dfc90d824f278e181491c86cf0d960a144fb880f05461acc068821f0d5e3e0413d8f76854701b4b3582a32b361494299851f04560cec18a83648a9701ac84144d382f2134c1c6817f097619ec36c95c109424fbcbde834d0d4a1cb43e082e90da6152c25093ef071a12ec33d86d92b825ef41a686a50e5a1f04174857b09b21af2369c18909421a942ab838d00fa3b2c01c8ed112ba333a269c38d02fe0624269417f897619ec36c95c109424fbcbde834d0d4a1cb43e082e907aa4a0c2f09285002e152c39684bb2b824f1c302959b247224fc59c813702fd134e25093ef071a12ec33d86d92b825ef41a686a50e5a1f0417483d50efe134c35986cd8af6136430d86bd88d258f2359c67b2b820e3403e93c70c0a1b3c14286b309563782359cf870b323e22269c38d097619ec36c95c109424fbcbde834d0d4a1cb43e082e90872152c250867b0db21a943098031087e23848b988e9112a0e3425d95c127de5ef41a6872d0f820ba41ea8557278e1814367828501a2596c2698f8081a300c421f88e723521dfc06882af09ca13a41158bf11e65175636c84bb0542175498094d107ea54ea358d3c727dd1aae5958b2d07062cba350c27512751a5e1ff85eb255d05c60b8800901751a3e8a196a08d1b08dc33445d58db212ec15083a726021754a684689b0f23e3a2dfc5110b7d1a0e2348b1c8cf30644c81466592ce11a400b8c7a842b157c0c782148cc3063c8b3465da2fa5c620bcc50d02f113be01c8623128d11e6066803b290e000a0f9c1f3018905e62d581791bde11e47a8904900ca51a401d8bc920b641ac95c823304f641e401c862303a6532414583692c0e223a0bcc47909de41e423c946902f2416a109c213264d13be71c84ef0b5511e62d584bb08f21974a348f471e9200e43118233128e190c32c465d8b5619846f7839b08f251a4255866524ea1324826890106e21972332c4ab24ea410232ac4a10ca9198e23693088cc311e42d5867b09424bdc330948500ca12ac21c94690392186c3319275209641341458c088cc7410482f862306e211b4615466188f212ac2d584bb00ce49d4264904b1206238c9db8fb9007a514432cc46d2d2111e62d584790cb24ae47a64659871a13bc7a644798b5600eca3484791bde2f241cd92b90cb119768b9828b2b991966255904520ae419c83e823304f6) (q (ReplayFast.packedGroup 6 0x3440c18bc931f200b40238613209a129cbad9044821309c4084418381a205e476280d109424fbc33d801b2eba0b940bc838d004e093c1cd9041046e41340c18705216e65cc62e82710dae08620c1c4a7071a009c82080332eb6184c20d904304e21a5c82940d182f2006c06881831792011c1c680271d8e46247654183803605e4068838d004e093c1cd867b2eba0e340138ec7046612849f782e51d9209ec62386d703061a5c76c41839d7e3c7c1b483ff0842315a068c01b0306034210fc52508cd060e33d98f90c262f24023959500620e34013839b0306462483e8235006209bca6488951212365c8414183a0ae5d6c253905e81a3006c38284a127de19ec00d975d05ca05e41c68027049e0e6c06882350306087c137821988420a8cc6d821921050a8e83a990909e24aba10fd055204e09d41b48c3a843313c462b4183846a00c43118ce72eb6129c13a906e81a35d4c00d402789424fbc25d839b0cf61b64b6e95c12ea63e8c32798e08037000c00d81791d8a086400d80272b2a65a40bc80d10c1a00b4023818332ee5a347b34183830646f44829879099212ac7b7418388ae162c9db8c0f1f99034625093ef0aae65a41c693a92dba0c0c0c180d10c261dfc00b92830312087a10cc01b02f23b1400d904b00360e341ea80272b2a5edc25093ef097665a433d83cf099a086448483a5086607b42b8884330ba2464321864f046e19a438686130f6e1aa210cc0272b2a17f400d83cf07aa05e4127806d208208dc26982ed2b2a0f3c6218c85099a24244218903124612849f783810cf61ab417c804704320a8c3098699088a1dd43bd866d191231f46458c5b0e2a1fc4a3542f9ab2a0f3c58f892309424fbc2ab99690cf6186c32a86a901461dfc5dc858f010e13a47dc42ed899a240c47199690b4e011c7dc93b72089009e013800281bf1dec1bc4027804e0e34126801b02f2037c18d8ee51dba3a5476d84a1074a3adc17c82ed1dd90c6e06f801b004e0e341268179063665dc7b386e91fae00bcb46431b8036037c25093ef004e0e341268557063608dc25093ef0aae0e34126831b05f20d64138836486370e941c68e5b05d20c6a1b2c35904165c7c7b74359ae3e3d7a18dd0551eba0d9480d40df80360e34013824d09420e949f7817905ca013421080df1dda3b7475b8edb07fe0da41388cb681bf0e3401384a127de0e9417297b702f209341278571086612ec00d831b01be42e42d2902132ee0da41388c3a8637011ca30831a81bf006c013838d009a0f3c33d84a108664fbc1d2824d02f2093c172826b30025edc2b884bb30ba194c32786c10e1a4c042e980df03520d649418237005a173c22d8086879f17b48294359a15e415480d8cdf1f99009e013817900363b12013c01b2096009c8db8179079e03542f084bb008e0c6c250801b071a19ec36c95c100fa0d640d443cf804e178425d8047063612841c6867b2f6e01f434d81a8842351949bd417f89ca1af2013c01b094205e433d817f004e42fc85c90b332ee435401984a709925d6c484861311621a9413886d70422436a013c179003605fc25093ef0aae009c37483ce804f006c25093ef0aae0e34013840288b719ecbc897930c2613a43528fcf0dae09c41058fde804f01b425093ef097619ec02180270c950f3e22b803308b6179cb1483cf1206303c471858a88b742d46078f6888af3f448578f61005e303a1e7d055079e3f321accdcd19b23d1c826818906b20192201d045208641347dc85e7079f06445c9417f89424fbc2ab838d02fe4ea4b6e81890c26186c3bf8cd9043f412c82286411f71006e00d800281a3128433d84bf04b61b64b6e87b707ae193cccc959a803703440bc8ed102f20e3400d821f03da03441e79595080618340168ecb0c465d6cbc884ab0bda3a9a201c1790036087c1c681ed01a20f3c250867b097e096c2b884332b2a5edcc2e97ad0c86193c375870d0f6e5e3c30984cd1212210c1198668879f0e34250867b097e096c2ab95950db20f54b6e877f0f6e0f5c32786cf0d960a142e88467002e013c94181891da25eb42c98921124a45cc8de95f52c063a6a068c38d043e03440f6c179008e060cb92860c8307128433d84bf04b615c436c93a92b82060a068c21f097e05e40f683cf0806183400b982f01a1100e250801b2b2a087c0f683cf02f265d433d84bf04b615c4219838d2f6e6174321864f0e1a1edcbc786130cd2251442188e31212580c266806b22490f3e0f684a10cf6087c25f825b0866006c1c686d907aa5b743db83cf0c9e1b3c36582850ba2566c027919f10a2213c47191732c0657d47c341ed8062128433d821f097e096c2ab83a500365654cb4817908ae116c3068017046a5a34c178f8f1ee23cac79e85ed080661e40c6800b12062414491889110a616442c994290efe03d4bc7861303d9116e0bc801b043e115c12784a10cf612fc12d857108665654cb4838d2f6e6004c2e86430c9e1c343db86a72f1e1b0435f861326da1c9c98085d30b8e08d42a7813d230e01fc580885520ca210c3464457894219ec25f825b0ae210ccaca838d0db20f549d496dd2b82184c3db870d0c9e1b3c36582850ba2566c0278235233e18dc427885322e62414afa8688843f000c0bc801b071a0c0c22b845b043d115e22b800289a717f4a258c6e88af) (ReplayFast.packedGroup 6 0xe148e58203077e4fca024c04d001e01bc25097bf097619ec309863302321dfc3d280450d3237a4ae0967727de138426e84d90aae4cb4100806d06ca58441cc977906fe1b441e0808b281a0122045c18903b6470c05f808b040e15240fb411980de65a4250800f00de5efca9e93ef0c6201341008119042204b40fe81f50ffe0e9a108d1f523720f0c190877b06fd0806caa800e809b01bc25097bf0bfa003c25096dd0efe01bcbdf85d527e64fbc0c48557009a083484c90a10b2646a448395ff1eb501360078e39097619ec36c95c109424ea403783c52cee4fbc26c84dd0aae5b749f983bf0312470ccb486110c621ac43bf86132f7e17549fc81db0402022c25d86d9040e54ec198804d2c6e0e12100c77f0c2647941b182010117082404585e921210826a258d8a840307240fbcda31b3634746198b95024e2ef20f6cefb1e223c3c1a78eae83ab47d43ac820282eb0fb4bff412d97e60c0c58081050c320ae46ab87fd1acd04565ba865f16e1041608285e90bda43da082d0fd0bd643d2071cdb71b6a1fd46a94091a80a525419d406f801e184425d867b0942470c9f993ef00de019c72282f901220e941748571086606a413596770e1a1634185872f025a023c8844091801e470c0378e4527e612849f780450c2212ec33d80910c5206a42fe83b50af218c4135858d025a1cbc392808f079d024600791c3019a391425093ef0976336417281c901c60244a9e95e7062a589c23684bb00ce0be4b4881eb25321b041fb940707ad024625d806705f24fbc1a682ad2cee07dc10984dd01224c22071c4a10cf616340ba86a481173fe489d8641223101be007808b0c6212849f793f32386184425d806f010a035403697b708161ac40d482e501c61b5c34c9627023204142fe8179022a41ac83a9909060504663628e1912c904562d696c723720fc496340e38942003cbdb840b00da4fbc02284bb0cf61a9c1b2834d09fa084499680e5073249da037c00f011618c49f984a10c2212ec33d86d92dba38e4ae0834d0d621c3490d81a901c601bc180839903da5012037c00f008a18c425084bb2dba0d3471c86110cf61b64ae0870d01c64cb49f784d9023201bc131804d281901be25d867b0db2570402291c3004201bc1009911058e1f74a68408b89424fbc007804527e6470c25d867b0b1a4ea4352877f069a1b5c0969387240248dc10c956d041224fc04581d52396442433d86a50dae589c9d4818901aa06a40bb82e7260217f43608445056e0e6c22d8457022a0e5c6a842b7856e083440187f7199634541c58d2e841b083484c42b788c6115c15b83ff0111118e6638cbf070632ca22dc39b08b6197c69d838b1a35116e69f838b1a3d115e1389064888b41ac837859920d9106e2368460855b12ec03382f9007e4d6401582ad27dd0e1e1cc838727dd100e0a983d78976019c17c803f013a4c240fa81393045084e01f8212876b12ec03382f926b21ac21d3c06d0c020e9a082c105073101260078049097619ecae086310c221a7c1da83d7069a13f4108811887e30064c0143d58fe236da10cd27b128214c40f5412d8d3a04b4101401b8976570410c833b003614cc4a0424d849a1aaa00dc1eb00350f3e0498554873732ec657838319890e1626e84d90a9d0dbe099802a86cb12ec10c97fe86b3119c29584628637252c5b58c86862b12ec35f8658811712ec35f808b08cd0c0e67b8d571b721fd46aa42f98e9225ca176c4bb2f6e3cc215acb57168a0ad459a42b79a220e2c695429f87fe354a126c24d07162d32126cb4b072e2d3a10fc06d043e5aea10cc3f507e21b42109c0e309f20462108c4f92ced081e6db8db30ff2354a0f6c6d9053e53443ee91fe8307146c2f1417982f232d429d8d13071634b2026c6d9053e01320bcc3f91a1632d2026d4d107d20b6a013c5e720d9006ebbe94052611003e00d800f210a013425093ef0ada19ecbae802732d2069c3dd98f901a302a41bf80a906420f8c43a83ca81530f241e3835110e9009e00d9049009a006c8358179004e1824127975304ea0e12013ce39004d01ae3118212809b05e400d8ecf009a006c824404d803605e4068804d0c1a011c126404d809a01b403594ef03da0c52035c01b01a238e402680a92b2a05e4304824f00d65edc036996909424fbc25d867b086660042b8985d06fe193ca28870d0f6e1aa4bde87350a96081c1e48325014603a401540a9809a006c06885a7008e12849f785752b2a05e4304824f00d717f482d826f18864624035911e809b006c82484a1042205e40c18047009a0344054869b0305013610880d103061a6c03694ef003605e4304824f056e01340d485bd04310ade03680470942181a10cc0bd08422ec2108c0d10432060c71c867b09763cc4250821127dd060e00d80d1030641aa151c051096a56f442c80b6849b0934872836f1f09093609d91891ee9060e00d81790305086625093ef0aee15e400d906b02f2034403697b7030653bc2349836830718240e98275056e462483c40d18036412471c83d50036034418181ed030604ec83c40d19c72128425d96dd069a4ea49f7824d0d9a38e4126801b07aa12849d496dd0e5a12ec33d86d92b824fbc9e394650c9e1b3c0c18051050a034425a8dda8307006c7a840d180623e7c5f891188037000c00d867b0736))) (q (ReplayFast.packedGroup 6 0x420424e87ef171603c2095d6cb17925ebc0d38b53091a19fc33e8017021614dc247923f08c239e2078d50f28d21f2c24e85eb071a000c7a68e2d1d963efc1878065033a23bc94293f11816519c8ec950319ea0fb443a81cf1a4e04ac0788b96863710a402894e52bfe0dc403d819d27e24142115c7ef001e17f411583a706360e5e00783968637129c2f5800307360c6a1d3c5eb0fde42043e584a1073b2e2c6db422b8bd61fbc1ce839520c617ac56b87ef213e51a476b8033285e08ac33783a58c26054a1cec5eb0fde0e54840431ba13e128406796f9015a010c0c4831b1f950e5e1cb90628737132c1c2c4bd00da1f2c25385eb07090e5e3e584a70bd6000c03684bd09960e1648083852ce623ec14286432602170c23343958f960e2e6db928b246a0e1e1358d4086870ac414683432dde358466b82b1051a30d46824385897a01b42f584b30f962424480967312be23ec32192bf08ce11f42df4375971633ca1b2c3a9073a201a1a7c2f504ea158c281836903164bb444086b310f90d0e682928b19f50c5633b83152d790cde1558b46866319dc14b8405029d0cae6db928b1aa50ca606d83d886371564651414b80a2052a18ac9610d6d0c3eafe89352b390c2e6338c21192d0c1e3f88cf085db4ed46cc876d270d0ba61038cff10061fec6e742c78cb60c3a15cc2591a790ade32b82b585f25e2c23342ad9b1a36443f88d8e854f037c12d426b8fd61f9419086f32371024e0498f40849715f4bd6419f8562067a073c56b01cd091e2578564822318c408842098fde08220b3c4b902cd08fe2b685d682171d240854219893a3e6a083c32b020d084e25e86ec842312741fd420d893e1072100c723068507ee31585b283ef12cc35c41f589525b0a0f6c665277d07560079832827310a49b24129801e4f42093c32f0fc5041e19a8b06820b0e5489584b51f21009e837802720d5040637a87010f81003e00785aa81cb1d143ba870d09ba13642a840938a7a4ed2037cd7b1af21fc46bb404d8bfa040c5ad401d82721482007ce39003a0134007806f0c2218c4347404d801e007433d806f093a184425d804d0d5101be19984bb0cf60cdcbdb95c12bba1b64153404d9c723e8a00ec01d290a19ec007806f01ca01349f983bd0b19013600e846d001e01bc07285a1020617f400e8105009a091425d8067025200fcbe282f90c225a4498481070201013603380932612013426e812703aa1a749f741d58cf6054e25086a4809b003c01f97c50976019c17c8611009a049e33d858c820b12ec037812701ca0074033841b001e00fc25d97c500ce0be4308867b08da5a4428c81052cc21afc3d283752f1e1df2093c00f01ca007401f97c5049612ec0a98247024d040635181010d820ad48324129801e01bc07285a10cf607543db858c82230c1c3db8738820f1edc3d2978a82031a8c35f830281cb0074a42800f0c220074318803f02220ed403797bf097619ec2fe812917a607b412281fb048e07d4704842306520f8c1f491eb0d320f2431884bb00ce0be401f867b08da4c2428c96770efa03945b28101020e5ec20f6c12902a60f9cbff83e507c601bc00781112f7e040c31885fd0c22007401f83b50c264ee48ee93f327de06242ab81ec82070834104810283db07b46118c2904b2306a0f6c17503da07dc0fec3711ea107b60f681f79f8e140484d41ed894e0dc4265890312463c941dc8f5282eb491483e4153801e007401f98eb025b12ec03382f908da07acb9f4129801e01bc088801d025207ec0fa812d055a1e941ba83c2825b003c71c823f048e12ec0934129801e01bc0888611003a18c401f83b5001e00fcc7584bb00ce0be423691dd03d64c2404e85190266054cb3b87a50fc20dd422583c2824f019c17c846d012104666d983d51b690446007801d00de044401f8067251e1a7c24284bb05f219ec23681eb01224c2428c96770fc217ca088c01d001e0c84191803f00ce4a3c25d82f908da100a082c67b2b821a8c026c7b717c50076026801d001e01bc308867b094204143548e390f6e1e9408882ed0e1904462b892f6820b1284026801d001e0114042860d2f6e102a045c5711add013600e800f1c7212ec33d86d92b8212849f784331ae24ea200ec06f09425efc2fe801c809312ec0f5845f01210076250804902320074007806f2f7e0e0433d86ad27e60114cb4860d27de06241d883bd1c122f3c2c6953d074e184c3198daf03ea01341068105041207b411b894b0fe61ff464d404d8116419484c804d1916316c6218c8719121c44a35408b8636013432281ec809b01340889791006600dc754404d9d8e657c82b4049803a003c03784a12dba0ef49f9401d80de1284bdf85fd0942013408c800f00de5efc33d808b009a003c03784a12f7e046402484bb0cf61ab409681290f4a011434c857b31c2133c26e84d90ca6470c9f9860d077e0edc10683652ef21b4405f8c331b3634746d18d531b6e34f4391812707a60072094c4a1009a0464096800f00de0114306806d02521c0c270839902ea0f0a094c06f001e1284bdf804d023218c409680450c1a084403699690c6615ec287877b07860e641c381330252153a0bac17506fd04b625093ee8233003cbd3806e80930134007806f09425efc33d804901171aa43db87a503aa4fbc2bd84dd1282) (q (ReplayFast.packedGroup 6 0x11a434940f5af6e0bbc07a41998dee18e2078c22b01e211a4b1e85051152126c84c8e3d1c724b0407ac4bd00da5844b5d85ad0a4614a430281cd033103c61158145053e42449b791b7213242442fd84ff1d9e08dc71c8e3d05a24a84b5f862d20d6450c13f81dd19b63f0c0788c4701ea5b6c65842d19d9e08dc127904904fa311a14fc587095a15642c3842b1d9e08dc24d82d127563f0c017829f23190b462c3842b29790ab61398cd284570b440a2849b25725d0c30990df1c7a3d4484884b50ab208ac84b8273055908ae24d971d09ee11aca6b97431c8a011c29c822b021d0b460a291b7257203342c39091067a3d42165d57d03fa072460f42b98d92119a156ccf920490a7e9a5885084d709fc1cf41f189d2341c9db4145a0be428c849814520fa070c0f84259822e47720a2d093071a126c0a290a71c8e000c7698469009608dc454963d16c231d439984f701aa093c3ff9637265212f4b08862d0a4e0732128c469039f22a4b1e96bb0c0a4d7a0a2c49b071a11bc9ae938b115213dc3098e431c8e000c86f8f55028a08ac0e790a4828b000c72197a9209a14e413e8145214908ae99480670e664c24086820780ce14a4099826332a507c63b28f5480931054207804883bf06540709516839f09cc0a241cd869a148c417877301ca096a0d2c86316d903c6623963b171d038e11988968127038c03d87ef03be003c3f780e3246a03c42f5807b03e21f2c0d280470bd64a0c67283bd01250696210829f20c504060239455000503c60d285eb00f61fbc00780f10f9607c42fe810100f61fbc24c800f171601ec3f78499001e073c5c48d5f0596341435381cd0cfe2e8c12c8d4881e3069403d87ef001e038c91a80f103bf17f4080c59f0bc103c624785eb16e603c408082e905a2339464284ff276a5bdc68e81df219208062348d7482031fbc8fa91e51a3a0d8c27f8b951b3603d4001869b1f9503c62f58b730efe0e343f780f105d20b4467282ed190a5bdc68e81df217643641d1859881e3040491e874323ea1c94179870d1a3a354c3b88d3d070641ca071c00f00f617ac24c87ef01c617f45c585eb01c603c410041cd8fde0732100c00308d20ab2078c4ff0a8658f2071c7ef03e2038c3e4811906ba03c20f8c7ef0715073e13585431b21038e3f780e2839b33bc183837481c70e1c07141a58bd61a1c1c6807b093210e43f7800f07022e2c0e687cb045617f42be87bb2d965ebc27f97bd1ba218bc5a981cf1b421c6c0d28d5f06820ec46938d490ec61e644c188b911aa08042768b9709a214bc6d541cd80f6073427f81a716a5073e3a1852d0a864f9427180191b29073603d84990fde003c5c585fd0bd62dcc67287ef0126104c1658d0301e204641d982b881e32f4c8f2862f0d45024e2f587ef01c6081c049923b23ea321468e81df20a101ee03d80f10fde003c852905f05b60944837842107fe073c2b7819d27e6413404b8fc7039a343a0e7d06f24060a3469496cd19f501ee078909305b6543ca34849d1c7203c43f7800f214a41f472380031da63f1c2548429039e00cc0f88f5500a25a346c984c92b8a01ec114861309ca41349e49515279a519a16dc7ef020603c400790a52126426c83e84a92cde3f1ccb48cd920de085403242a9833a15bc24e8b7d015a4a1406a91d9037a030418e42518f7659640e787430fde0c9c19987450846357a115c7ef065636dc1fc92352dde35046d882da81e303c43f7800f212e1f2c11582a920b6094405e8342855303c4115849d001e425c3e587ef04a251a476781f11ea2014400790970cee5a5a128ce3d1c72073a0f8c05f019e2e142c380ad00da06740f8422b8fde17f4081800f072a425a078c5eb0006094411580f0825765fc3f2877504b503c612887cb000603c415885eb0fde003c15485fd02560c3c1ff8f4b051e532c764846d2cd207de484890112be23ec0fb430f856210846b093b12dde3304bee8d2919f60a3cb7942a989421fbc1ce425181e20ac425385eb071a1fbc00790811cae094415481cf084241cc1ff8d5309962d6448480cd11623b5c019975b1a9a150cb0c8d5c8553003c2fe909f08522dcca1780cd0cde3b5c1d28dc484a3003c72b82b1094e17ac1c687ef04a2073c210907307fe3d6415882ab051633ea128c00f05621fbc2fe909f16e6156406a803b04a2108414fc29f20e50946250996925060eec7e5422b870a59a2078c22b01e20e5c00790631e9204ac82a87cb093a1fbc5c5836519e503c6115849d0fde03c40678b8516ee5be40568017033a000c0f8c08d097a557c4ca81f30536587c192825105c503c6078822b093a1fbc0078b8b061e17ac3e58db719e6543ca348429071a000c227831b03e20d946f68df11e4a3a4c01b8d971b22240c48085430a8a14dc29588e30552373c5cb8da11b5610fc3898615027e139c8c2851486cb17ac25384cb0f962424480892d11f60d94ace8c0b033a01920f8c4a71e963b247de803329ca07c4ac0837101e60674605431bad962f240e7848d002e0be2187d50f28d212742f58f591f960c6c76b40f181e2415a0e7d6cb034e54345a9412b96ee069c5be80d481e3003c2f5822b21021f2c24e838d0fde03c41d380cf02562e2c67996f9015a005c0ce859f0d4e5d8c6e8866f2c3a256c6a48563072640ba078c00f0456) (ReplayFast.packedGroup 6 0x73206cc14d010d02ae24d84b90f1e11a4454963d08be184c28284f701ba0bdc828408799aa021ca7b9042810f335424785e10312126c043906f18fe1394cca963c810f126c71c808701b2443473b963d0866518c1734087893611a425c851b115258f422f863509ee665a003c0071d9500460a590c2800f001c254857d015600440678065010e419c05a81fd20fd021e0678003132a06acaaf829b0cee12f4036806509521ab40db80871f7e4c7c9bb89011102257c09f802308ce41fc9d79767304e420a09fc4bd00da147c28d81f2816b1284b7c80ad008606a2008c011000d02ae0558011019e12a4001907f00da557c25091c30cee63a414280ad208a41f40cd81d30ab2419c13a8999268502ae00880cf00be02ac05a8e0324da22741ee91032cf2557a05ac0ab019e41140019067297e01b43c7818931d2166483e40ab819e19c4bfc819b297e411483e8277133250ba00dc27703fd00469838f4c800f3b2c05594f7015638e412180112102001c00190451e9a12ac1a18f4d00a212ac0af86870b5e066cbd39383090e006c7df8e2b1c4e00bcadd954305260a44264813f028224044609173111206d405a401b8aea4c44bef97690376056416a801a800f41147a684ab000e01940fe9066800f3d3402884ab1c56019433995bb052213244818901120a49b4a05917310a61724003842f085a02d49fa968d035a04f411482392b720db404393208023000c00880aba102003c83f40118486004405582af094e0d0e0a69066855f02ac7c4834b20dd02ae83e8f4d208a066cbd38485068619cc2ac85e7089e38ac7138fbf005e56ecb14950705260a44a178903028204fc463842f085a248c936891f0b921454377954b0eba0abc07985c0802315f483e84a700ca00445fa83b100a202acc6d906680230194339907d0bce07240ba857d1e9a0144a9c9045002228046098c150bfa06240438367082e646a1d8c1fd1ef90eae0c6816a8753033c1d44243819e0eaa102d69b2abe090cc2e863b236a08121d5d08107535a6c00143a78ef6096a1d2c6a90f620e5208bc3050342045c2ef408f8076068418295a12702080c012808f02250d0e1a198f087470f8c1f39784873f1e3c0f0439d894a570a1cdc00f0acd05c62b181b102e109662538258872f0d1c26443958dce003c37243938756132a071c61f01c50e2e3c3883c866f211419b43878c3a5e421c1c48f1ee507de14781f686df157cc65435d88c25a541b7431d885612c4c0642bb8c3a1902117c3fd045e0aea16ec77f106909662558fac828b03c40a2906083fb09e416e414584b203c40a2810120b50516078905d028a09640fe800308d258f4272995918fd09660a280f104b2416c82e9057094e543c6e58fba84b30514078831d20b60d7482a85e7094e156482b84292b56418c1c185e7094e11b41a085f71b9635d482082591f750d763c785e7094e156482b84292b56418c1ae838397be3b1a1aed05708da14e430e8d8f1d6a35fa1a0c0670cc50c7600181fc85e765bc97442c5a61e23820fec0f120b5064e3a38464823b00dc0c580db2bd24bac92f40f181e2047483f811d05e603c40c981fd2d7e3b2c14cd4f7208907f60c980f1023a07f40a282f3063a39ec14c9083091e0e0c253906700ca09fc2b182c503120d72162c0650ac6129c24f906731b60b14380837d150661ca162c5fb05890a660fe8193023a0bcc0789083063a123c1c180030ade127c25e825b0bf60a64a89860b043d0c7606a82cb0639064e179849f331207f40a284a7023a03c41a081751e9a064c032434185e60d0401f957c87075edc73c435d948611fa1a0c2f329220bcc0fe811d01e20d040d38383039205d41ae8845055630921c1d0830ade051a1aec35d21050d0608e80f1033e0d040e48175183d0d761c6849f06ba000a1a0c03b2afa0bca18ec1c902ea2c3a0fec0f120f204760e1831d1eae07f408e831d06810dd6019968c83fb0c740e18f57028a0bcc18e81c3180607f218ec31d02390d96aa28f6286c7129c30e96bf0992240c93681f885b70dc405a41fd807655f40e48371183d064e2b182da823b42540e18f5103fa666c17980f103265afc8ac804520d6520408e4343a8da5d64bef42cb893e54820fec2f301e207f40a2426b8c4e5feca4e40ef8ce203ba0fec1fd038609ac01f82ca82372e8c08d41fd8386109430e826b03fa0d0a1aec0670bf614e425d82f9058907f60ce81c903fa30721a1c03b093e02ba195c6fd1292002cc2242f381e20bcc195907e86671394c2c432b83860bcc19583331eae0d06b8f8ed486670cac179800308da300c669432ba12a0bce078832b20f60bcc0a2962912061564253827314864d2a195c2f3063b05142538488863711c46bf401d8aaa00742a94193b3361824127842503250c3eac88927276d069621481a526690bce07890792122070c179814484b3148c12c430789ca0962179cf51096a156499d42dba69e0a2c42d80b8803b135c00e41938c3a2c82078c2db0326051407882f3008e515424d971d09ca17840c48c7f21390bce0c984692c7a22a4399804709364b0407a90aa85db179c84e42db800603c20c9c0f10326000a168c007285d0a7e30f8e94832703c40a284691152184c25381928457187ca6241dd80ce136c26b8561005503c60789094839b))))) (q (q (q (ReplayFast.packedGroup 6 0x110c1d9d97b1e850ec612c80332cc604bc7d540d781ae3d621d3c429098e0e9c48140d781ae12a401981651e49035e06b996919b212a40328f4b1cca54d21d3c9230abe52d4a054101b2623d1a06bc3a7006612a42478439008604043098cad19a23e5c25c851b2a6a5604481890509ca21ec429982d2796119c31d82bf0056035c24843a7895200cc0b296631e69054e037800700a2054c98390a5010e58a40328903120a238c42993b71f96010c96a4153800e01bc71c991f260e42a40a9803309560bc60b28fca82a733640219283031265a425084ab0006395c8398065097204ecb57851b0c9a157c22a9051261a59dc17881ab215a1b742fc86c302a501be0378f52870f0144617434b80660e1a19fc6770abe063c1b4911127490ce6b019050820300ccbaa4011897a01b424f84090a360db418b84670ee6194434240078022415c0808011000e41720afc15f06b90b963438250854f38e40e3c2d3038d0a0e13a94088023004476580030022001c02394551da1083613b827920850046008800282db127c19f84330bea1a0491f951280371cb48ea87be802300440078007003641fc003801100365a8c83d8f4d2d460a9c24f8299008a5afc9f8957d041a0624028906731b605b413c8569197a0a0c1b642a7893e010c0d18bc927e20a9ca7b8f60854f025c25587d302ea38fa00dc04700365154007909c803738e402396a328aa006a106c2e52c3a4bda00dc49b29ee652482593f10312006c032816b808e126c25d8469035a22a422f82a680373d4c25d846908be05647e2816b213500460018011019e001c03684bd0b962cc483d849f2ac6398c5c281ed208a419c13a80cf31b62cb2008c003000e38e41d3801b041a0ce484080111e9a06749f884a900a2067483f9045250a47640d58dd72619004600881c702ea3d342548051261a2174429834b27e206240b6c16d00c90d2e028919f20890ce61d3907a80370e9c1a58f4d21020ce424f819d27e2014400d42d3833a15bc477849f0972146c2fa973b2afe4a94a3a82d2867312ac0e381751b764c320e3c49f0972146c2b4833908ba0db412d926307ea36a40e3833528250e9e02394551ea6011ca2a806e8023010c0d18bc925064fc4838912700223e2a00dd081003641121c7c49d097a15a422a825b0cfa17d428d923f2c86191a1b6c5f52c650d2e7c3930722450d0e19a98248403635401141938dba15fa0a0c749032501be983909e800f000c037800720ad01be003857d1c720504bdb806d097a080400784692e4a5aecb08966b0a3e1464ca48089093622a4b1e81cf265218d42d685230a520d3408692e916ca03943bd83990bc2050c5e293010d8201bc0a242f7872a1afc3ab96e0855f4ca4b30420184020aba179c18f00c90abe25e806d08d2011ca6b835c84035c942be8089055e1b840a287ef0bfa0802157c047093612f4bdb8e3908d206b403ec07d1151092e234835c82ff1b248da853e8283001c9604087981a57f2003c003010e001c5988e3902fe3a4c76b824b19aa17840c484ab028212ec2658903124611a4b1e845f09ca0564bda8590849712ac0a08ed7001e0abc125414182822572157ced7329e12ec00784692c7a117c2728159055d0b560078ed4854f4ca431a810c82ff0a9c66a85e1031205fc7498e39028212a4265890122e6259c027994682ff5ed44ae84a90996240c491817f0b21092e76a82d51d9105061258ddf08d24d542b9814085ab132c481892305e50a9e71c82a705ee0b52125c4b90bca092c952816708d24d543ec814085ef1ab40e642f38b72019216ad94905a90abe4ae84cb1206248c1578ea885ab257425484cb1206248c75484692c7a1394157cec9032231fc2cb878f1e390a9e0cc80472506062415382af1d410a9ec8a895d008e4a0c0c484a90996240c480889d054e0a4477342a7854e0abe0bf8c7e854f053c8374293ac522404148d173052e5b24a23425f895207f20afc45f00f9021e00380871662057a11cc995097a01b411c42438ef20e9a11cc23903e501f624c862f00f908e619a813708ce195ca0984de83db0de43bc82a682bf000c98385e103121ab423488a92c7a139463f8f5508d2057c4b341ad88d217ba0ccc49908d2066203ed3e500f9021e0038b31010e001a0ccc4b908be07b2049d075012641ba07ec4bb093611a4454963d08be0664399935f02b20bca043c087093638e40d6800301fa08e40258fca8473000c25584c9120245ccafe84bb093611a4025845f02b23f1a07ec003031a036c60980fd214a073623489671152057e9aa8071275d03f606d818d005e12ac2af815f2b765a3426482850452240c491808110f64ddc98e8003097611a4b1e845f09ca05642c880fd0b2a512c1c786db31be5c3a0d6cf59093606b4001804b1e4906b6001818d1c7237cc234963d09ca056463f8f5482b311a4b1e88a909364d54219981e828322a4c0f963c810f38e404380650282000c0ac90a919b23f2a0acc49b001e012c7e441418006335424d8141215241cc72b819103da11a4852825f2c79050666a849b001e41c4727819108d222a4b1e84e50e6613dc63f82f7214503667ab80ab801e3d62043c0651c72036423a84ab010e09e40a080ab329e3c920a5c57507b502ae25384ab000602ac7aa414189364fc40c480030f1e) (q (ReplayFast.packedGroup 6 0x194255855f052e19dc99c833e816b033c2a380b507523b5476b825f00c90ec676882f31d9105c61b48170814b02947608eb730723b0a052c39d08a660e425486711dce3aac1b48563031602921cecf1d1dd23ac40ad8f2082e3158c2538677052e2d9c431888302e10db6470932686b7613ccbd894885bb0a04c234211aed616520b6c4a1098211540df97f912e25104064409f9d8e008e0118007006610e416e809f0046001c16e81c3042200cc71c8569093e41842fa835b097e4a940b68193073a598a04fc09f06d90d6e0e18e39038e123c8788cd121e50b761ad80070046003c16e843920ca1b9403d435b800e008c00782dd022a08446c986130066560427287af2f1e53b216ec00f0046418c01182dd260e3d2216ec0030422003c71c82dc8423008c003821106b50e1e0218e0c86db598c830435b8066070c7a498b720c10846011905d0046001c1ad8089001e0454263890311c64edc48082111fca65ec831421199b2003c08a84c7120624041b6821120550db600781150852502c33b906286b7003c011800720c60d6c06a91c31e920e1c820435b800612841ad81bf2e760ae6260806d0a360ae4980435b801e418c032855f095208e2108d97b2059027e25584a7013d045625484a7220101be2b4840909820842011c00700de008c08a434f893e15bc0ce94810b3a16a2011c003019e558c24f96a300da12f4aaf89950b96398c14d8023015a0c5c0e58137229a4ebc364992504b5008e067955f050a558c25e8e632d46456424f8b85006610e4214831700ca65b409f834f087e23a44af802331cd0d3e82790711f920d3c8514317819e557c14d806d093e0c5a199c3851b2d08462fa821106b64a949f24329801e0b76bdb838e847310a4c96953482a70da413c9906822b01bc0038153022a08e4a878687093e10a406c8f251eaa0b7402296bf27e255f47a581890652019216ec6870202036211cc11502a6001c7ab98951ea904560a9806f000e0b74a87800f093e08e402293f12afa0624032833301b6304c08a433380ca003c02884291f8e3f2c33b95388473543c199836d04720fbc3dc91bd0bca2414aff436d89560db4ae383ee86db019409d904d02c2410a199c00f1f720e1c7e542dd800e01bc0a984ab093e00cca8782dd066601149f8957d0312019406d8c132cc6428a199c007323e0eca16ec4ab0066598c7e44239893e15bc0ce957d003206049fd81ab0b521794a724215897e12e47cc41539c7201bc2b4849f0bea054c25f92a502da081600181938bea15a492086c724120db20a9c1c70005045698390a4810f158cac6406f80de0ea4043806f000e38e40018115040a054c0c984a903bf129c8524193819e128405696f900862654aaf829b00da12f42e597b7085208e40dc817704b619bca09821f2d76119c298852b0326512c2638b69120613a4ad18fc682a704541028165040a12f4067804302a652fc0ca813482a7033c25e806d2f6e010c06b81532f2d045600180cf213e04548e1909c822b033c102811503be1284b2f819b04710456067955f053612f403685cb132a08148a5848f1d0e08540dc909d094202b40bb825b28265aec23385310a56064c08181151b25085606780d7016a010c8a4903d21ae41c40ad9000840b000c26080cf040a033c4ca81ab00da63a410a82dd036e0ccc1a5c0652f663f2a199c0cf2abe0a1426084a930ba190c702953485bb033c03698e9016a42a4c98904e842b033c2478215226a44dc8e19931218d085626080cf042a08160228204842b427c067955f05360a1426084290952077c250985d0cee190ca09932504b5077ec9890d6810f01bc1d48007010e00cc66888d3214904d60368995027e07cc233863b0269054e25e806d00860654070962b057e514410f40d780da12f44ca81f3026e183c09a408780de033c0038e39010e035c0db97f902a6077c001955f132a0a140d5820f11363f720efc4290566019206bc0cf01ae054e02284c1040a000a06bc687019e10e430e8425041a2cda043c06f0982123c06780071c723a1c04380d7008a054c102913682a700cc25495351b26241430988532f0e054a06bccd11ad24362043c0cf03be38e406b8087297d077e0df89950005021e2478e870352077c81f9137010e443a0efc033095254d46c989050c26214cbe18153a79652a206bc48f019e10e422699370ce254d482190c712060834036955f113a63a4142826906d24082043c369132a09e41bb8b2c80df01bc356808701b2021c003803301ae234c7aa40d7800e01bc0a980870066598c30e91af069611dc47485e50bda49fc7ad82dd03f1021e0a9806f001e001c1d8808701ad05967e499a32145035e255803302ca3f22043c00f01ae010c02890a3010e58a4032890303be241206bc0d7001e0ecc01984ab0006019428d96af261a06ac33a90ab0bda61e410a89052b0241c44298332876704ec82743b1b23e001a1d3c55f261d054e037800702a63d4a16ec68b0db61f6c20b82dc82a7003cc8f909c81af12ac019950b035657dc986813d10b6534c228406f80de001c0a980d71eb209641d883a7076e240c48088e3276e65ec79943a7894200cc0218cd9250606241db890312020ed447186dd087e040c30983a707650edeb148f54876b128421489031202238c21f86130d4a) (ReplayFast.packedGroup 6 0x162a043d4cb1ea6551401984a92b021394a9a890510a6240c93694cb0852021c04840938562070ca658f56812310a415984e91e45021e15998531e72616479d4055851e62d2029c00300aa003c0298ed680ab021c02a84012a690156043809705620aa404b805500a612a42148ec900ca37746ec81af1d25015604b82b1010e0aa404b84a900a610a4048828d00ca01547644091af6e021c029838d001e0e3c769408780a63b440438053025d021e04382b100a6024404980d523860372048c09132d2021c15884a900a6024c306802d2b0213a47544091810e024c04840ddb2623b92048c2b101aa470c02984a90992240c16b8090812705c404340919dba0d1c74a4087812e65a4254805303d23b4202ac2710cee021a029c0030122015401182b1001e014c12c80d523861324480890522e6214c04995bf0155024e4bf8f6c80a70244029838d001e071a048c05500a6003c04880dd07de46f448281df0991024602a800f20e6014c02a809327e602440d18189008a55f40078fcb214a019425383690ac613cc2644091af6e024206ed7b700a602461c6809081270e34029832900aa003c0ef800f0992240c47183388123003c1c7408b8e6618f202ac053006612a46c995810c261394671805500460ac4caa80550046532c06e813104e23d7a02ac033095256042728d930c26014c671806d097a008ca9a890912be240c01984a92b02139402982b1001e10a40cb82710cee5f5447a86430aae119ca76851b0dca024a029c0230562003c0298055011602443068045022209bc86c4111b2d2003c13781108123015401182b129960244306804502623d9a048c023095200ccac094cb0116015415884e932d2183402281311e4d022e02a80530046003c0458091001e008c0bf82b10dd26554088417f846209ec1ba8f8282233db472c8fdc8117008c01984a92996560404584e904e23e02045c2b10dd209c47944055801e044484f811100aa12f4bdb8053004600cc1c6800f32d21284137905127e65e9c0c4817f0c26371421f97912eb6429447085e52f32146c045917103ca176a0bfc00f02fe11d4253979908e65624852877f0bca146c1a5978f2b5105fe019800f05e1044602a806d097a008c019838d001e10a425495352b02240c48484e512be05fccb484a103ea0114bd386772faa23d432185572d76119c0fd825b026619fc99682b70a6204420fac131209505fe01195351212257c2548901120600ccac08055097a014c21484e932d212840bf97a70cee5f54a23940b0c8661747db417f804600cc254958109d254d4484895f120212f4214826f2faa511c321985d1fb1015602a80530046003c138907280ab014c011805504e241b202ac02300a654d4480827102e265ec837405380a6065c02a4091ae3e3ea202ac68700aa12ac06c405580461324480917312fe02aa029c00f032e427c0298197097a008c158800f00aa129ccb484a12f3242949db88e122e261740f2817f26010156019819700a6003cac084e932d23f2a029c197001e427c0078023032e014c2538237006601b425e9073214a082cc2e851b215a190c31d85f92512251ca7390510c260242029c2370066132492a89031212241447188b110a60b0c8f7910507a2015402983491caa394432e41978046037625495351b262424458895f01b905c6a9a890912be12a409bc06d097a146cb5b846681bb0a34bfb97d481234fcc18c81a880e3592c0388017003e12e422f8221032e0dcc17f8090816b06fc4ca40a58956129c7504097816a008c0038439091e029424f819d27e204dc77b8ee1012e07b47568f0b0c4e037209bc0b5014a008c0038137033a127c9f881f505a904de05a849f013e02940ce93f10046001c21c81370a263be476e81ed052e226c838413782e2127c0ce93f10872025c0f6820081bb04dc06e88950efe23a4c4c97e884033b5c7498ec51d523b540a79739026d07b624f819d27e215bc942818127f6540c1f6837903da1bcc3808cc882e3033c25e8e62826f189c08f40a5816a027c0118007026e05c47648065014a003c2148e931da63b542558563040216247544201801e3b5424f81a327e207d20b8c137000e008c04f8171016907ce24f819282e3127c0528204826f001c011809f016a05c409b800282e33b2403280a51d263b5c0b88ed2826f38e40038023013e02d40e380a5893e123c21480cf0a8e2e148ac80a52d465cbc75d8ee11d5a013c00a40a5819e456424f8b850a8e123c12f80a51d763c347848ee102b63ab2052c0cf22b2127c5c28547097a01b4aaf899503e60a6c1bb8325026e0c3423393af049a02942c08201073a3b02126d4992c3e093212fc317000502d601180b51da107d66b48ec4816b027c011800703ea0ea405a800f1d263b5476984ab0ab210a4c3a40b5800e008c04f80b503ea0ea40078e931daa12ac12f8dcb1d51097e0078ed51d9209e41d48e930956000c2ba9431238a059c76c861d072107d605a809f0046001c12f8e931dae3b2400184ab052e0cfc76a82790f1e613c1ad894924da3b4c8b98575097202e40d581f4867f097c7498cd91cb23aa212fc0cf1dae000c03698e9025f04bc76940b580463b4401183b1013e001c21480b504be003c7498ec900ca3b54255986c84bf001c011809f016a10a47498ed71d92))) (q (ReplayFast.packedGroup 6 0x13204bc0550046001c25586fc80ff126c06a91c0809b335407e40258046001c02a823701ba01341399067004a240c484890524da22744588853107a0b0c1c49585000a04aa012c0250046037424f806d0022132425386c720f9013601280dd0046001c00880552d7e613402684a7099203d4822404d80aa008ca7b90c0804b004406e8025009a008c003805504e60ac40228687167a08dcbdb84bb20ce41ec105814d12a2420c253894d12a649fc83e885311662424c2e811900fe0af43d686530c9e3efc09e828508661934980851b0e1a14242e6404d8046001c11b805505621a1c1278425033e65ac622402581ba008c003823700aa009483d8fbf005e050c1398673009a240c484890510f622c442982bd012e0a140f29300809b0e3406e97b7002212ec0118007056213343d698790bca01348e0908330ba146cc7286530c9e19d42498571286a02fc09b953e828765ac44b9044826f105417b402581ba008c02a82990342010c06e8023000e08dc00884bb00aa1a1c4d483050f5a2414429807f30b204f410f81130c9e00948e693808257002c8f741199292254c8b888b303ca4cbc15e411180ca0bcc99540f5920a214c4818891046e09f4018822a81cb59fc0d0830503ae17fc10140dd808e515406e806d29de126c00880e5009605ac35740e581ba126c036801113525e9c23480911152584409982628123126cbd389a900da53bc02397b709760154011800705621a1cb928469035a22a4b1e966b2c225aec15786350b5a147c291852902660d3497480e507321dec1e18bc5260255dc048814481bb0b9402a40118006015401180070562004408880dd09522114139823724a903760888119002303d402a86870046001c15886e1012600440a280dd066641f2049c023000e01541588687012503d602a86870046001c15886e101ea044406a82b1066d046601180072e3e3e32088c0550d0e008c00382b10dc211a415640f580aa1a1c011800705621b8404980dd20f612a401180550d0e001c158953512062424936895f026e0e2c0a240dd80464202049c4bd00da1b84023849b2e4a11a42238449009605140e796112d7616b4282852301ea46d49d7835d02564c0419197a72dae0ba2048c20902310156001809100aa3b52048c09100aa03740498705022103760488023000e0ac4caa80dc825f09c464f40dd8122037401180070562011c30640dd8122003c1c6805501ba09640118e9b1e063bf41498efe81bb06640078023000e3a6c7818edf04de0deca9a409180aa3b541c6800f01ba0242088c023001e3c0c003828d1dbe5af413791b11156008c7118006812301540118eca810f12ac01192c3000d015604380550046001c15892c080ab021c0239455010e011c24d811100da12f4bdb838d0046001c1588091025e057c234816b29ae06b445496bb2c2258f4b3586352652147c09985ad0a52148c974834d073203943bd85e10352050c5e2915d2ffe0ebc360841500aa03c20afc49b008e01b425e97b7071a0ac437080f10fde04ac23494d7035a22a4b5d963d06ba4ca49d785ad2f4e0d3466b8d5e825f044412880868223021c1c6800f01bb011c04fc4692c22146434d849900da12f40af844881235c94043c0870046024483f80938046001c1589954810f021c011907e810f008c0079081071a02440118007094201b425e97b70952024ca9a890912be5f5432181fb08ce084c10f8519013e41ec1ab86310f6a021a04fc90510a6240c33b8097a0fa568c168800d23dd024e0118171000d0246011907f00464114011800f2102008c0988006810f5e3c2d14079aa1e55f4099405582060462029d06704f64112026c5e720f9008e0298023009a01e424780550eca3c2a02ac087009a01e404884ab004601540298f2132861324774890312025afc44e917320e20a2c138897b0016099c132866f06d25d747604087810e01e603c80970122013425581108123008c7688079009a12ac264890311c610a424140878eca013203cc02301210136026805300460ac40e18e92809b008c0298097009a558cb5f992f1d2a35a4751404d80f2008c21c809f012e021c0268ea11d3e156405280531d4610a4b9b83b6809b5a8c06784c32e5e4c2c00b806908e2029c0cd81cb2f8e1b6c02640878046015476b407980060154011809f012e123c03c96a31d2501e67868ea500da033cbfc9675036e558c76181ab1d665ecc21340238066008c607805300460ac4ccd80dd012601e4aa282b1038600cc24f88d323823da203cc0930046037415880530386123c02a808706ca6184b5f80788127008c06e82b100a6070c02a8003025e3d540498f52825f0ac40e18087891e085404340dd80460ac402981c300aa0362049c61d1b89021e019851b2e62187411b804f2565015602a80870562014c0e180dc80ab021c02a8092810f025c2548093010e04465e4802d2cc5021e0438ed1012654d448184a90b0503760438e928127021c048c0531da9021e02980230562070cccd8093010e127ca9080230562014cccd81c30126021ca9a8903113a532c04896bf05823d2a048c0230562014cccd81c30126021caa28671071a54d4480848f29961ab421483651e72071cbd28f68810f551401984a92b0254d448188e324da532c0438f530872614c27483870862) (q (ReplayFast.packedGroup 6 0x53b41ca40118002014c9f981890942001c040803f0956003c008908100061324a428903120242948b380652afa336484f8fcb0ab20c7a040c0810002036466c80650abe025c255823881b3025c040800700065214a9a89031202238c9db997b1f8d025e040800700065214255801101d1020606c800700065214040800132d2543c66c906d20ba042c84d4081800e03640788003290a12aca9a89091202257c8b980810452025c82e909b291e16c42dd8238812f54d4480800100a6036400393f30312000ca42803f09562e6cabe806522ce417c837828f04e24952040c0d9000e03c4a9a89030102000402993f30312000c2368067007e12ac04e813d012e41747e280fb006e0024bad80f90c2662a204bc00701b2000c029803f120200049f98189290a2e6cabe806522ce025c82f40f18002014c9f984a1000e000c058800f0022415c83d828f1736068c0ce90671f7e0194ada907d0972115415598db06fa04ba04bc34720dd014e04b80d900a603c421480f5328600040079051310e412a07ac05301e210a42558001001e417c84d904d214a0a3c18a826f2f4250240ff837b0abe15741f080592a524e240da405380a6001c01d8bc9328612ac000800f208241441cb904280a70004003803b179202c400780112102411483e905720ce014ca048331248a420c2b7819d043103c62558001001e0044840907b01d30a4c83e40d9800251a40034001800e03a471880011eae03c406c80070562000ca428001214611b460180e901ea41c4b5f909d05da333466981650bfa11644108305092903d6000800701d212ac264890100065214851806701ea42740b2866123ba055c0328195051103d606c8001000e03a425584c9120245cc48488b1120622740019485214639247268c032a1e3f24145897b2b8a02e4b60800b00b2016c27384eb03660daa078c007000203a47188f573286413a06cc0f1000e03d4078800701d238c400080d90076034c5e483df036e427414a80651f923d5c001818901b613a4a42934121450366078800701a6000483880e90022001c001904f08da18fc21291cf029203647e440f180024182074c001002241fa06ec0111e9902fe36d91c7178220da049c00733120e0a013c49f0ade02fa000c09701e2024c06e8007004e38c400380030c3a00047a483631ea658a4481926d11c662049db843b1e960c1c79240018c3a129c00396631b96132400089031202238c8b9843b05b613941d087651f75024e0038e31004e024c7aa40dd81ba00442128027000e38c4253861d000e000c07e80e90bce58a42369841120635fc6b990411e8e49b41ca882d104e2084c408d4b1b02360c65498b481fb129c6e584a72cc600e411240dd804e417caa2904c804f03f400380d31c620044212811501ba009c087811c804f129c30e8007006e57a48de89052c521314001810f004e3d4c1ef846d06e20724615410f800e00ec5e4810e81bb045400380d31c62037408c811d823a001c31f8002823b129c7e285e730823ee208cc00701d7034c6e440dd81d60c3c06e80372bd223a493f83810c3a001c069968300ca04740fc41159ad24132087cd6920850436474927f047503c607880070006604c00887651e99042e084806481e3025c00880f120ae03f600380f581a60b6400140f1802203c482b80070022109407e80030216179ccb6803b01a603d2085c01120f503f6008907c81eb2dbca2e955481e3004482b80070022109404680d32d0607240ba996d161903a682e9545209503767e2861d006e19cc13c885681b30bd468b40bf833a16a2052c0d3013f127c8e04097800e5214001409189764a4c327806708d605049848041093622a4b1e863503ba042c08680968023001c001809100ce11ac0089309071a05ac454963d012f535c10340938eca417a048c011000e12ec949864f08d6003c020849b021d013628f82410259009636d98ee8023001c95c80108047053cb9c811e8023000c012800727720044026905d213e02248254011871a001c0208025013e001c01293b9009a004401182590122418c06c90a520a2179c119839281236564012800732ae013400884e5277231fc82f904d011308cc0914025809a0044011800708d6428c83090a905da437c370966901e207dc7ab4023804a004412c8023009a02242658903124649b482e86870dc20514003846b2c7a13940488cfd22010246343800708d622a4370861325ce0512026c00708d6034c454937f2c7900960118687000e023400881150dc2418c003808d0112132c3438145070a417a011c011004609641588687000e11ac45486130dc20514104965c8047437c0034011a90a001e011800700223b2a003c003004a013400340558dc20512003c04728aa004405280550046001c04884691152184c0434091802202940118007056201547508e9f0bce01fc14f965c810f0a2c1959180809b009402684692c9622a40278613012d01360e680111ba637540ac4025808e5154049806d29de126c02380550d0e11a4a6b81ad2c22073c454851f02d603a413185e1012206a2008c003010e009400880231e99004602394550046001c1588011004a013405f849b01aa0e3499b804b02d606a205fc023000e0ac41278237004a0354341404d8046001c158802500fe004402a8687071a) (ReplayFast.packedGroup 6 0xa6c0954039aa1e004e0078171002607d2012c0670285004e01c80250026658c8d7861d027a23a4470927f22e623b433980bf02920acc0a186db0bf21f6cc2d810f0a36059c33a8493035602cc45e40bf804a00e48d788e1002602c40f98163021d00e6009802501e202fc28d803900ca157c0c697b3057606ac3c38675025902fe012801301e24edc47088ed0852161c25896010a2202fc01cd3b711d249fc30e8435007204b2078c0f1025602c40f940f1b0c604ac0b1858681bb189430b80dc81d719cc13982c3259d03762cb8595040215742ad88f8807319cc1594013802610a4012803902be0524043c4b50ab20b148d74039836a004c25a84290256156416293b6802705040da849f0072069c0ce82150026019201cd3f101022d8c8d38214804b03640b8802503ea050401b988b0005009601c80eb004a07d40438d69007d021e30e8087042a07c413e40878c3a0f7c06e8586804b03ac0fa8141006e078c24380d32706062401c80250c3a021c07e84e9264e19cc47488e724fe21ac15980ff01e21b6c11640878c3a021c1ef80dd896210a4095932711c202fe1d38064810f078c01b8485042a187421f88e111da580428898e503e201e60e580678ce60a7a012c0d32706091403381a9004a040c0da812b16f60192033c03707be085430e8067061e04aa033c1c90f1e19cc13c9866809b1094000824f164100e604380d9089e08ac2128039033e059404e861f006a013416781e8809b11b40f583410a72019c06981d901ba013201cc1f5084a02fc1a0846d0a72521430e8079027a00fc1198039049101e60f58067007600dc03c861d02420774167805280f3076403c802a817f07d430e811908da07ac29c81d9089e08ac026c3410a3e12ec236969103d614e4a42806705f200ec069804d0056555404c81330a6a0f7c05f821502061f0c15b8dac8233034c23681eb0a7207641a0806701bb5a0c099803b0055021e06e8087028a046407480ab034607fc33982730c3a4cf208cc04503fe5afc10a849f01620354a4081190326004c0d7412183ea050433984290c3a4c9c47488e124fe3274090408782e207d4a42861d000606d425a808681bb099c16881ff0346051433982d5035e146c30e932711d249fc15980dd0cea10d40d5936902310b562148c9d05a723849b142d181a60b62133c2d105a60b520f9c26703e50b5606980e885a7029406c42d1813e0b6407442cf84660922161d2c510790ade3c4878f03950a6e25a81fc84fb0a6c0bf418b846e09ccb5a401386d2158c13c84b501b6062c92f847f1102004cbab424984fa074c124973929150ace3c3868a855f15bc12d42ad808603841d1819525290aa6cb180e8843b15d4a2881d5043a491c1f5818684cb0854b5f809c81cf127c2b7825b0d02099407392e4853f09e43c4986684ef187c13b986885372d8c0294223840638e425b81f504460a6c0b884290e12020414f80650abe07f4a5082150c26023a14fc29f31f6085214fd85325b225242ab91b1086d0a6e0fa84b709360a6c032855f03fa08540d093f101025e84006824c8537126c0fa84b7032a021c309974327e20a4214cc0d52b42024a01ec0630079052ecb4814a852b03548ac80e881bf0654070818101be5f3a11ec1fd00c901ce11e80728527066c10a4291810207d463b85868513189ca4e828130c90a1630f8031046a3a0a09ac4bd026909be25b829083db61f40f6422f84f608ba048ce450121099eb4482d280f3006403c41078646041a132c50b09f5098e0fe8214849b12dc126425fa2f2161a12cc3710369094625782ce849b0a5c8c8971684830a3c8d994570d69056e04e815b025100060008608817b000405e423b800240da10dc001043508e60008936846300042de422b80022d7a112c001228908860008e12843f0004745421980023a2210ac00120d5082e00090968413000471b4207800238ea102c0011d19080e0008e3c840300042f841ff80023c4a0fdc001219d07e6000912c83ef00048a341f5800242520f4c00121c9077e00090fa83bb000487a41d7800239ba0e7c0012279072e00091408393000489d41b58002424a0d7c0011e21068e0008efa833f000488d41978002444a0bfc001222d05d6000911e82e3000483c416580023fb20afc0011ff105360008ffa829300047fb414580023aba0a1c0011ff905060008fc2827b00047f1413780024472097c001227d04b60009098825700048484129800240c2091c0012071047e000903a823b000481a411980023af208ac0012065043e0008ff08217000478341018002431207ec001225103ee00090ec81eb000474240f1800244c2074c0011e1d03760008f1481b3000476740ab80023bc204ec0012179025e00090b081270004771408180024122029c001219500fe0008fd480230004733400780023d42001d05b00030204001801101560002001c00700021434029803f000e000ca429535120200447a9997b1ea900fe040805301260ac40008003012e4fcc0d1803e812f00440804093800212740298011000e51a404b93f3034600fc0494097800e0004a3480110735014e029808188f2001a029c01101b900fe003806708da0504000803f071a003c5cd957d06ba122c24681290c6218ac18886573192146403c870d04c61e8c04e97630a52)))) (q (q (ReplayFast.packedGroup 6 0x12dc0d8811300a900360828003001a00f61b8948e801b000c082800932d2085442d889d0581002e01e80b68013000c00684a10d0e018c10a8105096e02c4147800901024fcc8e1818901aa02ac12b81b502e205042ac84290cee09c49a1831f0016216c4bd4009801a018c10a800904f6041414380d880130414147868700ea082410381410156064417a8035036a0244035888f112645cc4579193291e08bc004805b00b206ccb6a80f880d700ec06e806b02e1037625081e6812300d417a827b020a21b4432889522e6464c0059740801b018c10a8003012225244a791a9014e07d447e9173020a0a3c338878f229e05040c8800d036a521412f400da2e612dc00640a7820a02444a49173266a0362048c0390121020e1388286801b1564b8a8593001a16d405d4073a8be5642031c063020a000c14780730282019405595b1036901ce03180b103ea066c2a080d52cbd018e08280030d0e00e405882ab0dc2020a027c85b052e12dc982804e8023004442d8297096e018c98280d880e319c447488e724fe46a4c6780dd0d21018e008885b290a51ec2c34011852e02ac338926d113a238c085801102824d8c0b84011a6ce15d405880432a1650c40708195035607040dd82eb06ce09b413481d104f20afc053821500e20bfc00898fb2cfe01cc06a401180220274080806301ca024a085c6711152184c08686910f1e042a086c27902170a4c2f040ab815607d205cc10d010102ae05c810501565214085947f0b0d042e92880fa8157042c0828297096e02c401c82ab01aa02ac8e1899d01265af4bd0889d0aae013a085c105052e02c401c82ab00ea04c205cc10528d2048406c404f8cee0a5c25b885b12ae02dca3d80b9009e042c0d584b90a36119c35d8116824319dc14b84b70242014405b885b028a33640b880650852502a0a2c297096e014405b885b11c604840a093b702e104c606a91c30002093c58a41219c72066401c858724a2082a08cc2813165045e25c818282271564ba6410d88f6161a082c0390415004e009813681e310a45b640eb91c224841088440817f089402f81f8815f082c02f8586807f053401f8251021d0246105985303e9023e098809c800b08dc0478005162d023e1468237057a2c5c457800b24e1010606795628073024404780390026003c0fa82031c72000c0ac858709620174020818b01b101060098203007238e40ac858700ba12c4215849b0866003c0fa846f00824e2c04a8065028253ec0404091811e00e425f8013040638e4095800302b21f4c95c85f50ad2161c0a080d9005e1712047c0130072003c71c81f5040605642c3842b096201740478065012204acb9e826301b2157c00781f5002613540a0818d005e028606d8673269623dc47f885b107e220c05b826125d9024624d8433008e003c71c84ff289e58145e4840d0cce460a047c49b086638e4101800f03ea013466a82e7008204ac10a868101b21e3c9cd828528022f1c040404188de010417384470866518a01cc00f0026023c048849b009600e4ca784d5042a01940fa81fd025502460478013012202840a081b50256156405783ab00c902be2348e390256003c0fa814119aa05ac10a808103221e3c1408692814300e40a08587036a04ac050916f00c9028600781f50256004c66a82150f1e1564215800f03ea09e4339951c8123028406c800f002614e424d80912f51028606c808f0142003c2c38003036a07d419e812a81435cf4009408faa1e004c95c804d002603640238bc9042a021e0328067828205840da404d808e55f201ec86300cd00e605884b1020900a615481dc802705c40078039010e07d400999630005004e0fa801300061c24040401381b200a400980b1290a00f40fa8215290a1f4c21480650256161c001855f0f1e12c40f0403d897e045c4d4808f32fa1214243922503aa05ec36280a08053004c0588029084a00f4ccd81ff0c3a013201ec57501c206540c2832d00861f4c0ab93e7022600f415687c52da202fc0fa861d015d02fe2fc87db106502be10a80bd056e356a01ed50b038203840ca8043097e561c0578487043a3cc401e40298aea004c0708195030a0d9c058832d03b600a40558295053208540ff878f01d500a625f83ad090e542c0dd81c10aea03840ca818500861f4c0ab83a131f605549f382ad0f8a00a41ca85f90fb64b6c21a4029ab82608c19d8063075e00a48d18226810f00e404381f501e2004c3e98065025646bc30e88e911c2228c8b880bf042a08c40a981fc817f014409d8637017e020207fc10d235d03c600980431c720654070950b035607040dd80f1043e039409d81f903f6146c4a0940d25f903c6009950b037607040d580e1032a010c3e98e39040604ac07885870a36250421a940d067604b408982ff0f0e0c0410a82dd010103c60708195008603960288f932935021e01c808703ea036400987d3290a034c0db821500ca04ac18e8586810f004c70780d88073003c01c80132a1e10a40da81f5010e04aa05fc22901c902ce24293fa80cf10a49984039801e00e403380d903ea02cc12c8429000606d403284b50ac619cc139828b269e4d0c42d912e816707d400983a109ca055c2148003036a04ac25a855901660e7c10a40b3afbe09ac040406781b2004c0698387036e08540da81f500ca) (q (ReplayFast.packedGroup 6 0x4bcb9381dc80c718140314067874a1a92031c6ff278e55d43db80cb0d5205f4054405d800e143423897b700da128468c825b32d2003c02e857130ba146c32186ff00c64db48da93af0c0a032c191870d0b8e6374393854e80c71284003850d01b21a9435487b1072a2e140b8928901010176036857b32de1bdc38582b52aea195c1a180ca80b71c1cb2840518eae4e5a027c04f035252fa027c49f170901360cd94be807b1b6c15084c32af60324a888069037a317a01dc67312a2157ccb04039800e00e42868e30807300e401e803b026e02740039813032e023412881e8807b001c01c800f1c6205c201dc039000e65140b840398c42001a004c5870102094410540078012001a014c11f00be0452011c00f03be025c23d80fa803f15d40df84c1001e539c2f185f928de061c00f84a12eca11543f3401b80da12f4125401382ea13a40a140098026008c00d82b1007a00e400480b1025e03a461b8053005201fc0bf40138046006c009803d007200240e4812f290a090407e4023809a00ec01185690bea08540d3929d02e10136026803b00e1013600d8083020900ee01d8023007202c415385868077006c01e805d2e62041401d8215003600f413f805d051e12dcad994dd25ae25241c4984e8077006c01e810500465afcbf684e501de2e6c049401b8036008e00981b48037000c011804d089e0414027803d00721a1c32486df00b6014400d84251b7e0c6cc50865b04aa00ec069812706460b845e4841e8037013c24f803d0d0e011c27f96051792006ca27405b807a00e434380230dbe04140268649089e013c02296bf110e085413c8cec8047013402785f50fa6041401e80b100460114052957d080e016c0b8895900ba018c01e405b9c72013402785f5093e041427f85b7047e4ca428b805d007a19c425b86492636494c47981ab12be4c542ee4023810201440278569028e1f4c011814080a3013c01e861326de65aa011c21500460412026c04d0b0d0036006825a809b013c01c80b1054d004e027950f0025009e283935d01b1004e004812b007a004c0a08039004e00ec105867117360854abe804c804f036401c820b00a200f4009849f028219c4013812d00b60854026819d27e20cc4040405b807a5afc02d4027807a19c400985fb004e0854b5f813b0101009e009849f028200f4026819d004e4fc4040404d885212d42d7825900ca0f349cf4027aa26009c272877f0511004e01e80b1009a01c403a80d500ce01cc009806b186e04a404e8045290101ce023983a80e301c40b8404d828201340388013034600ec05280d3179252040ad821480e34ae406c404d8b5e05c40238bc9042a013404340678b5e00f401c81e903be019c02386710f96515412380fa80d700f461b81410ac605840d2826480cf00f401c868700a9018e01b931b0c3a52aa02cc35510e900f601e800903ea04ac02c8039041602240014059a8d203640188039041638e40ed80b1017208d40e38297054606d201ec081001200f4095404f801204aa01ec0452d7e543cabe8215007a38e40328039041600e4058806724a2071c2c3403dad7e0854022957d00720364052820b000601943018109114606d443094851302161a006c647001a1762008d681061a0d44171400d8ae61dcc12d400b807a46fc8d74009807200440278171001210ac0e6858680130034004800b009e05c4b9e80d9005e01440828011015601940c6855f096e0282027c105002202ac338800d001601942af84b70852230c169400d801a0502008c00d0282041414b800b04b208ec25b806526ee21fc441885f002202ec02880d88023002408294692e7a07d407881708017002c055804f02e204140088469262e161a005c04f02e2002c10a8009020a06d402c81f512a209bc4a44059a8d2036402884b7052e02dc42d885d113a23c40a797a3010264542c3404f8016085400681410322002408284b7006e13a402781b50ab201640fa80630cf204b436e997b01d5018ecbd892080b31564214867100e5013e006814100160854104820701561e3c2d784e90322041413c8071276d002e0068009020a0f7c66a814102e20364028800b036a15d4027400b820a19dc14b84b70015013e9db88e3009d003602c8215034200240db80d309aa041425b817101b20144019800d052e02dc708885a801b002402c8215036e034c06c8051020a00340fa805b849a020202cc00d020a12dc02c82f303ea19c4031808100b6653c0b8405b8f1e0a242c2805a80c70414006805903ea0bcc0c48009096e4fc4a6a85e1090a03640b895090356525c9864059801a002408284b703ea1e3c02c823c80b710a49a2811880b3065407081f5070209e402d80d900a2093402c808080b7034ca6a863f052101669f880b317a100f630e98c4801b010c004868732d251a4941821519b2062406c8051020a12dc03280ab06d2096417d4009807a1a1c00680030012041405883870446035201ec1f501620034004838701aa0654082996927e6020410a819501c2010c14181ab01be0c840ab93e0801b00f4055800d036900f601e8215020a000c34380090162088c03280d501b213542af95a1034a023a01ec687000600240828223014d00360018105096e156401e885b001a0164cc5812280b300e400685af020a000c01e885f1262) (ReplayFast.packedGroup 6 0x1394a3880c3007600a400e88e7056e0dba012c02103ea020401e800700520a0404680d903a60da40124029800e002c014403d8416001c140808d01b262e4b9281708073001c046827701b1008600380cf0982041c01f8e3905420a94010402581da09da010c08d2ee500361929426800b0ac4002400b801a07d40038039032a023406c8b3102e200cc00680210016033c16587c3042a0adc30e803d19d201e401284e904f2337201ec2b704f233aa01cc007166205c400680210016033c16587c3042a023406c93831222109401e85fd02060adccb58dac8043001c01080cf2e5e066cb4c4021800e0034598819b009a008200cc019000d002e00585fb000e033c020834e803b13d40034017a9ee0202005c043000e005c36d800d011a05c400e8039009a08540fa812b01b21e3c30e800b03e2053201cc007002e1b6c0b8800d011a03640258215033600e2025c0ff007b1a840fd4039801a00860fa8007011a03640b8803304160204c6c91a70419007600380cf070d005e00380cf001a38e400b803f007a010c00e8021238e00e401bc007019e470424097c7006d00e60038171011a03642fc81f5007e38e48e38039084a0cec3ab804b0426557caba87010fda20c43bf800b0415012e23882c680872cc4003403d800e00fc0678e39011a4a5c150803d2ee500fe0038be700be085c1024017800e2cc400b403b817e001a01cc007011a0a742088c8e802f001c006803f019e38e401c801d0042005c8e3829d05bd008600380cf252e041c25e80ae803b001c0678069037255ec4ca80ae802f001c0678e39011a471c19d875700a220dc3b58043007655ecb4d82a1007a005c01082e12b320072021c00712e25fe408d4039800e38e404684711a3201b405a969b020e00e42e5803a807f1bc437d98bd1ca62c1201dc33b238e1d5c9d94039800e01a40dc80c4806f6444171402b869a4682011c4c10ad213fcbba88670e5a581200fc1c52f7100665f3805f04090056260800680270da401d40118002001600880430006313c0034001800209c4003800d001e082c032860306d2228443f8013025604441a281ab000a128c95e80d88027543c008c141001a0194007820b0002001c00884a1170a004c1388002802700041b480db0012001c0088171006e4fcc0c484a1170a000c1468603315a2284470887f02de155c2b1843d0022001c006800107024fcc0d484a1170a021400784e529da01bc0da4011801a003c0048001028205c4105806501020f34214943305ea09d400a889f10d2224c03b803901b10036008800f001a002400384a10982143400f85750296036428d825b041619bc01540118012001c006850d01b2003c10580110002004c09581710852000c0da9447051a09c4ca54013846e000a008c00d000e003c0048001070212845c280cf2df238e466c816d015a005c05784bd2f6e557c4ca8107174206e40bb825b0cfe004c00c8011025a17f4081807b059a05e45cf830280230e0436e91c7002205e200cc67d0cfe38e4007869500f604b48e387a905c6454415a400d80020e040f64009808e001c250800f001206b425e97b708d2012c177807d00350026003862101b200340f780071662008c00681ef001e0022006c00d001e082a006c0070c4203640038b31001a04f498c810e801b001c598802f00b1000600384a100022cc4023821532d214342d3800f01b2006c006963100ce13dc282867f0cfa086c01780191c724e6a00cc0f503ae6294102400d801e006c06c863300a500060008019042a12843d2867f0d52184c007800732d2003426084548033000433f82152d7e5dfcc7c4001800e1284000821532d22f245bb96bf034e1eec00c805d09161234bc1803f01a1017600082151792005c00c8007094201043dd81a72d7e5964cb4805d055e5fac3dc95030cfa0dcc045867d042a1eec351806b07961cdc031831280d720b42118063864e48fa02ec2150f760174b2a806307920f1c39b83510625018eb74837f07da032a02ec2150f760342009d52b0fda0fcc0644001802619ec337821500020174003850d01b265a4105802b825605c401981410b0e13a42578057273204e4288801f00c90036015820a800319ec00399690416000400699690c2600ae0958171085205040da944706d9003615c81ab037e04ac0b8820f0281000600397b700da1434cb4867b0cfa124c24684a100ba617428d964d28e20ae437f863b22a255d419a8323065e06fcaaf815d06fe033c015812d072a003466084230d4614dc2a1830b0f6e549c9e480008057001c03687b12c92059c408881702a20f1c0b980a300550176003850d01b205c401984290cf665a4105812b028206d4a2384e92be1004e0098214807f096c06081808027001c28680d932d2003c250801300ba5e9c2d3819b002e597c067806704a6018cb47803e80c712f4b5d806304b5017600384a100ba12f4b08964d30e2096a02ec4a1001e082c0b88033000e014c5c28059800662942c340538172082a01fd7a7033600041278bb318e608e401f805318da016c045405381ee03cc62980591719004e003850d01b205c40199969001e128468c847104b601b4bdb805d2f4e066c2ba85772cbe033c000824f00ce184c9b6806306b2014c3d88699020601ec63e80130395014e007830900a6))) (q (q (ReplayFast.packedGroup 5 0x160238005002a00dc1018e390416161c01380190026010400d8032800b126c00f80470002001400e80070416161c0138013238100763f780032f4e082c0da803b003a0a3467d96ef2fc5008601082730005006e014801b1562008c06c401b80360362020c46f01b1004e00980d88033006406c403f804a039a007c00f231900866018020804f4c6400140238032026200dc0190135005e0008140801f08dc0014009a5e258c402384970866003c2fa854d004500060008171004e543c0008171001207d424d812b002e26a410a994f001a0192000c003000200c2003c01b000d008e0118006807b14740034005800a015201dc005017900e60f28006806f5c940034033acea001a018c007000a070a016d66b000d00a60638006804b130c0034021800a418200fc0050dc1000e0028002803b0014210401980c2001a009c0cd000d002e0368006800b001400581f50102001c5988171000e189c04680d9006219ccc46400d831e004a005c005001a001c005808d01b2033c04f93832e8a06240b88429006600840db8025003203f400e81cf0292047402b930b0ce6036c0d591af256223848b8883b04ba05a200cc0210016019400380cf238212042438019004a06dcba28171013e007c05780070db64c2c08181ab1256050200cc0070e8e1d1400c82a10da9007e00380cf2382120400f993f020e38e4c88833b05fa0494b9780ae804b001c06791c10902041c0228e3900da5edcb51955f004a52a416482fd18626172010c007019e5d148e08481020e4e0c0c48045013e38e40058215009e0084014802d02460da401b803b00da557c012813f29520b242338301186100de00382150016023436d930b2d461f0c0fb847106ee1e2c69b402d800e0854067974502e2023407f80d88053001c067809f042a5d140b8808d01b203fc0e740218442086410f801384f2004a006c005000e033c0058021001a009406b802d008e05c40fa996b087e23a444a80390101009600396a3019e002c012400d800e00dc010803f019e38e404680d9001a5d14152817111be00ec014803d30c50036003800d015d00f62149820801b001c010803f019e38e4005808d05424c2c006972e806f00840da400da52e0034034833b178a323a012c04502690086003803f019e38e400584c1327e007c083833b0042009410a95632c8e06dc2098b3105c60d4c1af8361084a00dc0368995027e51c437a870100b60dfc2e6970c806f001c0468255200500960038021019e1304083803f1c72007cc9f833b0016023406c8381004a027cba2804f008a644401b8301046205c4be183f108320494963861317ca) (ReplayFast.packedGroup 2 0xbc339849b1c72080c0128047000215640048587001605ac01e8469035a00b4032813308920254015800d031a0e643098243042a0f0c64680490259002621584ad293e003a003c49b000600dc21982031c72005c2c38095001219cc020812b005e003c428926d10f64d5c8c08039025a184c33a85252c61)) (q (ReplayFast.packedGroup 1 0xa000c1f50042001400381b5236e005c71c8203008e004c017800102564a84b5f9455007e08542c38065001e158c1b4885110f619aa000c0170026) (ReplayFast.packedGroup 0 0x2200c40b8800103ea005c040803501c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42537 : (runProg 6 (evenMask 217) (s42537,get4 s42537 0) p42537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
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
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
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
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [28, 55] [32] 0 0 (by decide))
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
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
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
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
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
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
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
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h52 h56 h70 h80 h85 h86 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s42537 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3280,Z7280,(R u1 Z3 1)⟩,⟨(R Z930 u86 86),Z4227,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R Z1627 u16 16),Z5180,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u57 Z2490 57),Z6211,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3447,(R (R Z7451 u16 16) u80 80),(R (R Z167 u8 8) u36 36)⟩,⟨Z1113,Z4496,Z1113,Z1113⟩,⟨(R u101 Z1889 101),(R Z5393 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2738 101),Z6564,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z486,Z3689,Z7680,Z486⟩,⟨Z1347,(R Z4759 u8 8),Z1347,Z1347⟩,⟨(R u108 Z2155 108),Z5567,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2939 121),Z6845,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z666 u69 69),Z3875,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1500,(R Z4895 u8 8),Z1500,Z1500⟩,⟨Z2332,(R Z5776 u36 36),Z2332,Z2332⟩,⟨Z3160,Z7122,Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3304,Z7314,(R u65 Z26 65)⟩,⟨(R u91 Z979 91),Z4288,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1656 u80 80),(R Z5221 u86 86),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u52 Z2555 52),(R (R Z6305 u16 16) u80 80),(R u52 Z2555 52),(R u52 Z2555 52)⟩⟩,⟨⟨Z193,Z3522,(R (R Z7478 u16 16) u80 80),Z193⟩,⟨Z1184,(R Z4556 u36 36),Z1184,Z1184⟩,⟨(R u101 (R u70 Z1941 70) 101),(R Z5422 u86 86),(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,⟨Z2800,Z6743,Z2800,Z2800⟩⟩,⟨⟨(R u27 Z518 27),Z3742,Z7756,(R u27 Z518 27)⟩,⟨(R u91 Z1379 91),(R Z4793 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2222,Z5640,Z2222,Z2222⟩,⟨(R u57 Z2955 57),Z6881,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u70 Z714 70),(R Z4004 u8 8),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1516,Z5065,Z1516,Z1516⟩,⟨Z2374,(R Z5813 u56 56),Z2374,Z2374⟩,⟨Z3188,(R Z7149 u104 104),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3325,(R (R Z7399 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1021,(R Z4352 u86 86),Z1021,Z1021⟩,⟨(R Z1737 u38 38),(R Z5318 u86 86),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2593 u116 116),(R (R Z6328 u16 16) u80 80),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z335,Z3574,Z7526,Z335⟩,⟨(R (R Z1226 u8 8) u56 56),Z4616,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z1999 101),(R Z5452 u86 86),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2839,Z6776,Z2839,Z2839⟩⟩,⟨⟨Z579,Z3792,(R Z7807 u104 104),Z579⟩,⟨(R u27 Z1396 27),(R Z4815 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2265 108),Z5693,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7062,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z766,Z4092,Z766,Z766⟩,⟨(R Z1547 u86 86),Z5087,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2406,Z5854,Z2406,Z2406⟩,⟨Z3207,(R (R Z7193 u16 16) u80 80),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3388,(R (R Z7431 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u21 Z1053 21),Z4420,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z1813,(R Z5363 u36 36),Z1813,Z1813⟩,⟨(R u52 Z2651 52),Z6364,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u65 Z437 65),Z3632,Z7633,(R u65 Z437 65)⟩,⟨Z1252,Z4676,Z1252,Z1252⟩,⟨(R u121 Z2109 121),(R Z5487 u86 86),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R Z2908 u104 104) u116 116),Z6797,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z621,Z3825,Z621,Z621⟩,⟨(R u91 Z1429 91),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2290 37),(R Z5749 u56 56),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3111 57),Z7085,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z896,Z4160,Z896,Z896⟩,⟨(R u27 Z1572 27),(R Z5154 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2433,Z5974,Z2433,Z2433⟩,⟨Z3252,Z7229,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3291,(R (R Z7296 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R Z934 u86 86),(R Z4240 u56 56),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R Z1631 u16 16),(R Z5187 u56 56),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u121 Z2523 121),(R (R Z6233 u16 16) u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z178,Z3463,(R (R Z7456 u16 16) u80 80),Z178⟩,⟨(R u21 Z1150 21),Z4508,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1894 101),Z5401,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2771,(R Z6608 u104 104),Z2771,Z2771⟩⟩,⟨⟨Z497,Z3694,Z7696,Z497⟩,⟨Z1352,(R Z4767 u8 8),Z1352,Z1352⟩,⟨(R u108 Z2159 108),(R Z5594 u56 56),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2943 121),Z6851,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z671,Z3881,Z671,Z671⟩,⟨Z1504,(R (R Z4900 u8 8) u56 56),Z1504,Z1504⟩,⟨Z2342,(R Z5780 u36 36),Z2342,Z2342⟩,⟨Z3173,Z7132,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3308,(R Z7335 u104 104),(R u65 Z33 65)⟩,⟨Z989,Z4304,Z989,Z989⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5251,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2573,(R (R Z6310 u16 16) u80 80),Z2573,Z2573⟩⟩,⟨⟨(R u70 (R Z295 u69 69) 70),Z3539,(R (R Z7486 u16 16) u80 80),(R u70 (R Z295 u69 69) 70)⟩,⟨(R Z1196 u85 85),(R Z4572 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1961 37),(R Z5430 u86 86),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2804 u86 86),(R (R Z6749 u16 16) u80 80),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u91 Z541 91),Z3747,(R Z7770 u104 104),(R u91 Z541 91)⟩,⟨(R u91 Z1383 91),(R Z4797 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2253 108),(R Z5659 u56 56),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2975 121),Z7042,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4028 u8 8),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1520,Z5072,Z1520,Z1520⟩,⟨Z2379,(R Z5832 u56 56),Z2379,Z2379⟩,⟨Z3195,Z7161,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3337,(R (R (R Z7403 u16 16) u80 80) u104 104),(R u65 Z69 65)⟩,⟨Z1032,(R Z4364 u86 86),Z1032,Z1032⟩,⟨Z1761,(R Z5324 u86 86),Z1761,Z1761⟩,⟨(R u52 Z2600 52),(R (R Z6337 u16 16) u80 80),(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R Z350 u69 69),Z3589,Z7537,(R Z350 u69 69)⟩,⟨Z1234,Z4632,Z1234,Z1234⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5462 u86 86),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2845,(R (R Z6782 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨(R Z589 u44 44),Z3810,Z7834,(R Z589 u44 44)⟩,⟨(R u27 Z1400 27),(R Z4823 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2269 108),(R Z5704 u56 56),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7070 u16 16) u80 80),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4108 u56 56),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1551 u86 86),(R Z5091 u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2414,(R Z5863 u56 56),Z2414,Z2414⟩,⟨Z3211,(R (R Z7199 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3415,(R (R Z7435 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4436,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u108 Z1846 108),Z5370,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),Z6380,(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩⟩,⟨⟨Z455,Z3639,Z7647,Z455⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4692,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2135,(R Z5493 u86 86),Z2135,Z2135⟩,⟨(R u57 Z2915 57),Z6803,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z639 u5 5),Z3841,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u21 Z1455 21),(R Z4869 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2304 101),(R Z5754 u36 36),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3124 57),Z7090,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z905,Z4180,Z905,Z905⟩,⟨(R u91 Z1586 91),Z5160,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2438,Z6006,Z2438,Z2438⟩,⟨Z3260,Z7239,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3295,(R (R Z7301 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R u27 Z945 27),(R Z4256 u86 86),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1641,Z5192,Z1641,Z1641⟩,⟨Z2537,Z6240,Z2537,Z2537⟩⟩,⟨⟨Z185,Z3489,(R (R (R Z7462 u16 16) u80 80) u104 104),Z185⟩,⟨(R u21 Z1160 21),Z4524,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1899 101),Z5410,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2778 u38 38),Z6664,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z504,Z3710,Z7730,Z504⟩,⟨Z1356,(R Z4781 u8 8),Z1356,Z1356⟩,⟨Z2170,Z5605,Z2170,Z2170⟩,⟨(R u57 Z2947 57),(R Z6858 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z690,Z3886,Z690,Z690⟩,⟨Z1508,Z4988,Z1508,Z1508⟩,⟨(R Z2351 u38 38),(R (R Z5785 u36 36) u56 56),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3179,(R Z7137 u104 104),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3312,(R Z7354 u104 104),(R u1 Z38 1)⟩,⟨Z1001,(R Z4324 u86 86),Z1001,Z1001⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5276 u36 36),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2585,(R (R Z6314 u16 16) u80 80),Z2585,Z2585⟩⟩,⟨⟨Z300,Z3550,(R Z7504 u104 104),Z300⟩,⟨Z1201,(R Z4587 u36 36),Z1201,Z1201⟩,⟨(R u37 Z1971 37),(R (R Z5439 u56 56) u86 86),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2824,Z6761,Z2824,Z2824⟩⟩,⟨⟨(R u91 Z550 91),Z3754,(R Z7775 u104 104),(R u91 Z550 91)⟩,⟨(R u91 Z1388 91),(R (R (R Z4803 u8 8) u36 36) u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2257 108),(R Z5665 u36 36),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2979 121),Z7047,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z739,Z4052,Z739,Z739⟩,⟨Z1529,Z5077,Z1529,Z1529⟩,⟨Z2388,Z5845,Z2388,Z2388⟩,⟨Z3199,(R (R Z7173 u16 16) u80 80),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3352,(R (R Z7409 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z1039 u116 116),(R Z4384 u36 36),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1786 u36 36),Z5341,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2636,(R (R Z6341 u16 16) u80 80),Z2636,Z2636⟩⟩,⟨⟨Z385,Z3599,(R Z7544 u104 104),Z385⟩,⟨Z1244,Z4648,Z1244,Z1244⟩,⟨(R u57 Z2067 57),(R (R Z5468 u36 36) u86 86),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2856,(R (R Z6787 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R u108 Z595 108),Z3816,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1421 91),(R (R Z4839 u8 8) u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2273 108),Z5732,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3075 u44 44),(R (R (R Z7074 u16 16) u80 80) u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z830,Z4124,Z830,Z830⟩,⟨(R u27 Z1558 27),(R Z5100 u86 86),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2420,(R Z5871 u56 56),Z2420,Z2420⟩,⟨Z3234,Z7205,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3433,(R (R Z7441 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u21 Z1097 21),(R Z4456 u56 56),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5376 u36 36),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u37 Z2703 37),Z6473,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z471,Z3645,Z7657,Z471⟩,⟨Z1307,Z4708,Z1307,Z1307⟩,⟨(R Z2141 u44 44),(R (R Z5504 u56 56) u86 86),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2930 121),(R Z6821 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z644 u5 5),Z3860,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1470,(R Z4884 u8 8),Z1470,Z1470⟩,⟨(R u101 Z2313 101),(R Z5767 u36 36),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3138 121),Z7108,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z909,(R Z4196 u86 86),Z909,Z909⟩,⟨(R u91 Z1596 91),Z5166,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z6111 u16 16) u80 80),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3265,(R Z7257 u104 104),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3300,(R (R Z7306 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u91 Z970 91),Z4272,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1650,(R Z5214 u86 86),Z1650,Z1650⟩,⟨Z2548,(R (R Z6295 u16 16) u80 80),Z2548,Z2548⟩⟩,⟨⟨Z189,Z3514,(R (R (R Z7467 u16 16) u80 80) u104 104),Z189⟩,⟨Z1173,(R Z4540 u56 56),Z1173,Z1173⟩,⟨(R u101 Z1937 101),Z5415,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2790,Z6737,Z2790,Z2790⟩⟩,⟨⟨Z509,Z3718,(R Z7743 u104 104),Z509⟩,⟨(R u27 Z1365 27),(R Z4787 u8 8),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2198 108),(R Z5616 u36 36),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2951 57),Z6872,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z704,(R (R Z3991 u8 8) u86 86),Z704,Z704⟩,⟨Z1512,Z5057,Z1512,Z1512⟩,⟨Z2365,Z5796,Z2365,Z2365⟩,⟨Z3183,Z7143,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3316,(R Z7374 u104 104),(R u1 Z45 1)⟩,⟨(R u52 Z1009 52),(R Z4336 u86 86),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1712,(R Z5314 u86 86),Z1712,Z1712⟩,⟨(R Z2589 u116 116),(R (R (R Z6318 u16 16) u80 80) u104 104),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3566,Z7516,(R (R Z324 u5 5) u8 8)⟩,⟨Z1212,Z4600,Z1212,Z1212⟩,⟨(R u101 Z1995 101),(R (R Z5444 u36 36) u86 86),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2831 u56 56),Z6767,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3759,Z7789,(R u91 Z558 91)⟩,⟨(R u91 Z1392 91),(R (R Z4808 u8 8) u86 86),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2261 108),(R Z5671 u36 36),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z2998,Z7054,Z2998,Z2998⟩⟩,⟨⟨Z761,Z4076,Z761,Z761⟩,⟨Z1538,Z5081,Z1538,Z1538⟩,⟨Z2395,Z5850,Z2395,Z2395⟩,⟨Z3203,(R (R Z7188 u16 16) u80 80),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3382,(R (R Z7425 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R u21 Z1044 21),Z4404,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1797,(R Z5353 u36 36),Z1797,Z1797⟩,⟨(R Z2644 u116 116),(R (R Z6346 u16 16) u80 80),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u1 Z408 1),Z3615,Z7555,(R u1 Z408 1)⟩,⟨(R Z1248 u86 86),(R Z4660 u56 56),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u121 Z2096 121),(R Z5474 u86 86),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2889,(R (R Z6792 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R u108 Z607 108),Z3821,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1425 91),(R (R Z4855 u8 8) u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2278 37),Z5737,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3100 u116 116),(R (R Z7080 u16 16) u80 80),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z878 u85 85),Z4144,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1565 27),(R Z5148 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2429,(R (R Z5969 u16 16) u80 80),Z2429,Z2429⟩,⟨Z3240,Z7210,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3441,(R (R (R Z7445 u16 16) u80 80) u104 104),(R Z162 u8 8)⟩,⟨(R u21 Z1104 21),Z4472,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1882 37),(R Z5380 u36 36),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6536,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z480,Z3665,(R Z7664 u104 104),Z480⟩,⟨Z1330,Z4724,Z1330,Z1330⟩,⟨(R u108 Z2147 108),(R Z5508 u86 86),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2934 121),Z6837,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z654,Z3866,Z654,Z654⟩,⟨(R Z1495 u85 85),(R Z4889 u8 8),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2322 101),(R Z5772 u36 36),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3149 121),Z7113,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z923,Z4212,Z923,Z923⟩,⟨Z1606,Z5173,Z1606,Z1606⟩,⟨(R u108 Z2467 108),Z6200,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3271,(R Z7267 u104 104),Z3271,Z3271⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3283,Z7282,(R u1 Z5 1)⟩,⟨(R Z931 u86 86),Z4228,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1628,Z5181,Z1628,Z1628⟩,⟨(R u57 Z2493 57),Z6222,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z172,Z3449,(R (R Z7452 u16 16) u80 80),Z172⟩,⟨(R Z1121 u6 6),(R Z4499 u56 56),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R u101 Z1890 101),Z5397,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2740 101),(R Z6570 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z488,Z3690,Z7688,Z488⟩,⟨Z1349,(R Z4761 u8 8),Z1349,Z1349⟩,⟨(R u108 Z2156 108),(R Z5568 u56 56),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2940 121),Z6846,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z668 u69 69),Z3876,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1501,(R Z4896 u8 8),Z1501,Z1501⟩,⟨Z2335,(R Z5777 u36 36),Z2335,Z2335⟩,⟨Z3161,Z7126,Z3161,Z3161⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3305,Z7317,(R u65 Z27 65)⟩,⟨(R u91 Z980 91),Z4292,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1657 u80 80),Z5228,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u52 Z2557 52),(R (R Z6306 u16 16) u80 80),(R u52 Z2557 52),(R u52 Z2557 52)⟩⟩,⟨⟨(R u70 Z284 70),Z3524,(R (R Z7480 u16 16) u80 80),(R u70 Z284 70)⟩,⟨Z1193,(R Z4560 u36 36),Z1193,Z1193⟩,⟨Z1958,(R Z5424 u86 86),Z1958,Z1958⟩,⟨(R Z2801 u86 86),Z6745,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u27 Z522 27),Z3743,Z7757,(R u27 Z522 27)⟩,⟨(R u91 Z1380 91),(R Z4794 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2250 108),Z5642,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2956 57),Z7037,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u70 Z715 70),(R Z4008 u8 8),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1517,Z5066,Z1517,Z1517⟩,⟨Z2376,(R Z5819 u56 56),Z2376,Z2376⟩,⟨Z3192,(R Z7150 u104 104),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3326,(R (R Z7400 u16 16) u80 80),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1026,(R (R Z4355 u56 56) u86 86),Z1026,Z1026⟩,⟨Z1750,(R Z5320 u86 86),Z1750,Z1750⟩,⟨Z2594,(R (R Z6329 u16 16) u80 80),Z2594,Z2594⟩⟩,⟨⟨(R Z347 u69 69),Z3575,Z7528,(R Z347 u69 69)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4620,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z2000 101),(R (R Z5454 u36 36) u86 86),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2840,Z6777,Z2840,Z2840⟩⟩,⟨⟨(R Z586 u16 16),Z3793,(R Z7810 u104 104),(R Z586 u16 16)⟩,⟨(R u27 Z1397 27),(R (R Z4816 u8 8) u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2266 108),Z5695,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7063,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z768,Z4096,Z768,Z768⟩,⟨(R Z1548 u86 86),(R Z5088 u86 86),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2407,Z5855,Z2407,Z2407⟩,⟨Z3208,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3390,(R (R Z7432 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u21 Z1057 21),Z4424,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1814,Z5366,Z1814,Z1814⟩,⟨(R u52 Z2656 52),Z6366,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u65 Z441 65),Z3633,Z7643,(R u65 Z441 65)⟩,⟨(R Z1253 u86 86),(R Z4680 u56 56),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨Z2112,(R Z5488 u86 86),Z2112,Z2112⟩,⟨(R Z2909 u104 104),(R Z6798 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z631,Z3833,Z631,Z631⟩,⟨(R u91 Z1430 91),(R (R Z4865 u8 8) u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2291 37),Z5750,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3112 57),Z7086,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z898,Z4164,Z898,Z898⟩,⟨(R u91 Z1580 91),(R Z5155 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2434,Z5990,Z2434,Z2434⟩,⟨Z3257,(R Z7230 u104 104),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3292,(R (R Z7297 u16 16) u80 80),(R u1 Z10 1)⟩,⟨(R Z935 u86 86),Z4244,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R Z1632 u16 16),(R Z5189 u56 56),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u121 Z2525 121),(R (R Z6234 u16 16) u80 80),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z182,Z3465,(R (R Z7458 u16 16) u80 80),Z182⟩,⟨(R u21 Z1151 21),Z4512,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1895 101),Z5402,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6620 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z498,Z3696,Z7702,Z498⟩,⟨Z1353,(R Z4768 u8 8),Z1353,Z1353⟩,⟨Z2160,Z5596,Z2160,Z2160⟩,⟨(R u121 Z2944 121),Z6853,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z677,Z3882,Z677,Z677⟩,⟨Z1505,(R Z4901 u8 8),Z1505,Z1505⟩,⟨Z2345,(R Z5782 u36 36),Z2345,Z2345⟩,⟨Z3174,Z7134,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3309,Z7338,(R (R u65 Z34 65) u69 69)⟩,⟨Z995,Z4308,Z995,Z995⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5271 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2574,(R (R Z6311 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R (R u70 (R Z296 u69 69) 70) u86 86),Z3545,(R (R Z7487 u16 16) u80 80),(R (R u70 (R Z296 u69 69) 70) u86 86)⟩,⟨(R Z1197 u85 85),(R (R Z4576 u36 36) u56 56),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1962 37),(R Z5431 u86 86),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2805 u86 86),Z6750,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u91 Z544 91),Z3749,(R Z7771 u104 104),(R u91 Z544 91)⟩,⟨(R u91 Z1384 91),(R (R Z4800 u8 8) u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2254 108),Z5660,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2976 121),Z7043,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z724,(R Z4040 u8 8),Z724,Z724⟩,⟨Z1524,(R Z5073 u86 86),Z1524,Z1524⟩,⟨Z2380,(R Z5834 u56 56),Z2380,Z2380⟩,⟨Z3196,Z7164,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3339,(R (R Z7405 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1036,(R Z4368 u86 86),Z1036,Z1036⟩,⟨Z1762,(R Z5325 u86 86),Z1762,Z1762⟩,⟨(R u52 Z2604 52),(R (R Z6338 u16 16) u80 80),(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨(R Z352 u69 69),Z3595,(R Z7540 u104 104),(R Z352 u69 69)⟩,⟨Z1235,(R Z4636 u56 56),Z1235,Z1235⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5463 u86 86),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2853,(R (R Z6783 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3811,Z7835,(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1401 27),(R Z4826 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2270 108),(R Z5711 u36 36),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3052,(R (R Z7071 u16 16) u80 80),Z3052,Z3052⟩⟩,⟨⟨(R Z773 u80 80),Z4112,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1552 u86 86),(R (R Z5092 u36 36) u86 86),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2416,(R Z5865 u56 56),Z2416,Z2416⟩,⟨Z3219,(R (R Z7200 u16 16) u80 80),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3417,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u65 Z126 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4444,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1848,Z5372,Z1848,Z1848⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),Z6384,(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩⟩,⟨⟨Z459,Z3641,Z7650,Z459⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4696 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2137,(R Z5497 u86 86),Z2137,Z2137⟩,⟨(R u57 Z2917 57),Z6804,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z640 u5 5),Z3854,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u21 Z1456 21),(R Z4874 u8 8),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u101 Z2307 101),(R Z5758 u36 36),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3132 121),Z7092,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z906,Z4184,Z906,Z906⟩,⟨(R u91 Z1590 91),Z5162,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2443,Z6008,Z2443,Z2443⟩,⟨Z3262,Z7242,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3297,(R (R Z7302 u16 16) u80 80),(R u1 Z17 1)⟩,⟨(R u27 Z954 27),Z4260,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1643,(R Z5198 u36 36),Z1643,Z1643⟩,⟨Z2541,(R Z6264 u104 104),Z2541,Z2541⟩⟩,⟨⟨Z186,Z3491,(R (R (R Z7463 u16 16) u80 80) u104 104),Z186⟩,⟨(R u21 Z1162 21),Z4528,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1901 101),Z5411,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6733 u16 16) u80 80),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z506,Z3713,(R Z7733 u104 104),Z506⟩,⟨Z1357,(R (R Z4784 u8 8) u86 86),Z1357,Z1357⟩,⟨(R Z2193 u44 44),Z5606,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2948 57),(R Z6860 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z695 u6 6) u16 16),Z3888,(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨Z1509,(R Z5020 u36 36),Z1509,Z1509⟩,⟨(R Z2353 u38 38),(R Z5786 u36 36),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3180,Z7139,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3313,(R Z7362 u104 104),(R u1 Z39 1)⟩,⟨(R u52 Z1002 52),(R Z4327 u86 86),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5294 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2586,(R (R Z6315 u16 16) u80 80),Z2586,Z2586⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3551,Z7506,(R (R Z321 u5 5) u8 8)⟩,⟨Z1202,(R Z4588 u36 36),Z1202,Z1202⟩,⟨(R u37 Z1972 37),(R Z5440 u86 86),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2827 u56 56),Z6762,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3756,Z7782,(R u91 Z554 91)⟩,⟨(R u91 Z1389 91),(R (R Z4804 u8 8) u86 86),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2258 108),(R Z5666 u36 36),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2980 121),Z7048,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z744,Z4056,Z744,Z744⟩,⟨Z1530,(R Z5078 u36 36),Z1530,Z1530⟩,⟨Z2389,(R Z5847 u56 56),Z2389,Z2389⟩,⟨Z3200,(R Z7180 u104 104),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3353,(R (R Z7410 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R Z1040 u116 116),Z4388,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1787 u36 36),(R Z5342 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2639,(R (R Z6342 u16 16) u80 80),Z2639,Z2639⟩⟩,⟨⟨(R u70 Z391 70),Z3602,(R Z7545 u104 104),(R u70 Z391 70)⟩,⟨Z1245,Z4652,Z1245,Z1245⟩,⟨(R u57 Z2070 57),(R (R (R Z5469 u36 36) u56 56) u86 86),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2857,(R (R Z6788 u16 16) u80 80),Z2857,Z2857⟩⟩,⟨⟨(R u108 Z600 108),Z3817,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1422 91),(R Z4846 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2274 108),(R Z5734 u56 56),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3090 108),(R (R Z7076 u16 16) u80 80),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4128,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1559 27),Z5112,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2421,Z5958,Z2421,Z2421⟩,⟨Z3236,Z7206,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z139,Z3434,(R (R Z7442 u16 16) u80 80),Z139⟩,⟨(R u21 Z1099 21),Z4460,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1878 37),(R Z5377 u36 36),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6494,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z472,Z3649,Z7658,Z472⟩,⟨Z1319,(R Z4712 u56 56),Z1319,Z1319⟩,⟨(R Z2143 u44 44),(R (R Z5505 u56 56) u86 86),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2931 121),Z6823,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z645,Z3861,Z645,Z645⟩,⟨Z1476,(R (R Z4885 u8 8) u56 56),Z1476,Z1476⟩,⟨(R u101 Z2316 101),(R Z5768 u36 36),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3142 121),Z7109,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z911,Z4200,Z911,Z911⟩,⟨(R u91 Z1597 91),Z5169,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z6112 u16 16) u80 80),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3267,Z7259,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3301,Z7308,(R u65 Z22 65)⟩,⟨(R u91 Z971 91),(R Z4276 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1653 u80 80),(R Z5215 u86 86),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u52 Z2552 52),(R (R Z6296 u16 16) u80 80),(R u52 Z2552 52),(R u52 Z2552 52)⟩⟩,⟨⟨Z190,Z3517,(R (R Z7474 u16 16) u80 80),Z190⟩,⟨Z1180,Z4544,Z1180,Z1180⟩,⟨(R u101 (R u70 Z1938 70) 101),Z5416,(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,⟨Z2791,Z6738,Z2791,Z2791⟩⟩,⟨⟨Z510,Z3719,(R Z7745 u104 104),Z510⟩,⟨(R u27 Z1372 27),(R Z4788 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2201 108),Z5633,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2952 57),Z6873,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u70 Z705 70),(R (R Z3992 u8 8) u86 86),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1513,(R Z5058 u86 86),Z1513,Z1513⟩,⟨Z2367,(R Z5798 u56 56),Z2367,Z2367⟩,⟨Z3184,Z7144,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3317,(R Z7375 u104 104),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1010,(R Z4340 u86 86),Z1010,Z1010⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5315 u86 86),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2590 u116 116),(R (R (R Z6319 u16 16) u80 80) u104 104),(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R Z326 u5 5),Z3569,Z7520,(R Z326 u5 5)⟩,⟨(R Z1222 u8 8),Z4604,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1996 101),(R Z5447 u86 86),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2832,Z6770,Z2832,Z2832⟩⟩,⟨⟨Z560,Z3760,(R Z7803 u104 104),Z560⟩,⟨(R u91 Z1393 91),(R (R (R Z4809 u8 8) u56 56) u86 86),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2262 108),Z5688,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7057,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z763,Z4080,Z763,Z763⟩,⟨Z1539,Z5082,Z1539,Z1539⟩,⟨Z2398,Z5851,Z2398,Z2398⟩,⟨Z3204,(R (R Z7190 u16 16) u80 80),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3384,(R (R (R Z7426 u16 16) u80 80) u104 104),(R u1 Z100 1)⟩,⟨(R u21 Z1046 21),(R Z4408 u56 56),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1801,Z5356,Z1801,Z1801⟩,⟨(R Z2645 u116 116),Z6356,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3616,Z7556,(R u1 Z411 1)⟩,⟨(R Z1249 u86 86),Z4664,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u121 Z2100 121),(R (R Z5477 u56 56) u86 86),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2894,Z6794,Z2894,Z2894⟩⟩,⟨⟨(R u108 Z611 108),Z3822,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1426 91),(R (R Z4861 u8 8) u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2281 37),Z5741,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3105,(R (R Z7081 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z883,Z4148,Z883,Z883⟩,⟨(R u27 Z1566 27),(R Z5150 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2430,(R (R Z5970 u16 16) u80 80),Z2430,Z2430⟩,⟨Z3245,Z7212,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3443,(R (R Z7447 u16 16) u80 80),(R (R Z163 u8 8) u36 36)⟩,⟨Z1106,(R Z4476 u36 36),Z1106,Z1106⟩,⟨(R u37 Z1883 37),(R Z5381 u36 36),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2729 101),(R Z6538 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z481,Z3666,(R Z7665 u104 104),Z481⟩,⟨Z1331,Z4728,Z1331,Z1331⟩,⟨Z2148,(R Z5538 u56 56),Z2148,Z2148⟩,⟨(R u121 Z2935 121),(R Z6840 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z656,Z3868,Z656,Z656⟩,⟨Z1496,(R (R Z4890 u8 8) u56 56),Z1496,Z1496⟩,⟨Z2325,(R Z5773 u36 36),Z2325,Z2325⟩,⟨(R u121 Z3150 121),Z7116,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z924,(R Z4216 u36 36),Z924,Z924⟩,⟨Z1608,Z5175,Z1608,Z1608⟩,⟨(R u108 Z2473 108),(R Z6202 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3274,(R Z7270 u104 104),Z3274,Z3274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3285 u56 56),(R (R Z7293 u16 16) u80 80),(R u1 Z6 1)⟩,⟨(R Z932 u86 86),Z4232,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R Z1629 u16 16),(R Z5183 u56 56),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u121 Z2516 121),Z6224,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z173,Z3456,(R (R (R Z7453 u16 16) u80 80) u104 104),Z173⟩,⟨Z1148,(R Z4500 u56 56),Z1148,Z1148⟩,⟨(R u101 Z1891 101),(R Z5399 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2748 u85 85),(R Z6572 u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z491,Z3691,Z7691,Z491⟩,⟨Z1350,(R Z4765 u8 8),Z1350,Z1350⟩,⟨(R u108 Z2157 108),(R Z5583 u56 56),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2941 121),Z6847,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z669 u69 69),Z3879,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1502,(R (R Z4898 u8 8) u56 56),Z1502,Z1502⟩,⟨Z2336,(R Z5778 u36 36),Z2336,Z2336⟩,⟨Z3169,(R Z7129 u104 104),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3306,Z7318,(R u65 Z31 65)⟩,⟨(R u91 Z982 91),Z4296,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1658 u80 80),(R Z5231 u56 56),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2558,(R (R Z6308 u16 16) u80 80),Z2558,Z2558⟩⟩,⟨⟨(R u70 Z288 70),Z3525,(R (R Z7481 u16 16) u80 80),(R u70 Z288 70)⟩,⟨Z1194,(R Z4564 u36 36),Z1194,Z1194⟩,⟨(R u37 Z1959 37),(R (R Z5427 u56 56) u86 86),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2802 u86 86),Z6746,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u27 Z524 27),Z3745,Z7758,(R u27 Z524 27)⟩,⟨(R u91 Z1381 91),(R (R Z4795 u8 8) u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2251 108),(R Z5647 u56 56),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2973 121),(R (R Z7038 u16 16) u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z716,(R (R Z4012 u8 8) u36 36),Z716,Z716⟩,⟨Z1518,Z5067,Z1518,Z1518⟩,⟨Z2377,(R Z5828 u56 56),Z2377,Z2377⟩,⟨Z3193,Z7158,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3327,(R (R Z7401 u16 16) u80 80),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1027,(R (R Z4356 u56 56) u86 86),Z1027,Z1027⟩,⟨Z1752,(R Z5321 u86 86),Z1752,Z1752⟩,⟨(R u52 Z2597 52),(R (R Z6330 u16 16) u80 80),(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨(R Z348 u69 69),Z3578,(R Z7531 u104 104),(R Z348 u69 69)⟩,⟨Z1232,Z4624,Z1232,Z1232⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5457 u86 86),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2841,(R (R Z6779 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3794,(R Z7815 u104 104),(R (R Z587 u16 16) u44 44)⟩,⟨(R u27 Z1398 27),(R Z4819 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2267 108),Z5700,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7065,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z770,Z4100,Z770,Z770⟩,⟨Z1549,(R Z5089 u86 86),Z1549,Z1549⟩,⟨Z2411,Z5856,Z2411,Z2411⟩,⟨Z3209,(R (R Z7196 u16 16) u80 80),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3412,(R (R Z7433 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4428,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1815,Z5367,Z1815,Z1815⟩,⟨(R u52 Z2662 52),Z6368,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3635,(R Z7644 u104 104),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4684,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2117,(R (R Z5490 u56 56) u86 86),Z2117,Z2117⟩,⟨(R (R Z2910 u104 104) u116 116),Z6800,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z634,Z3835,Z634,Z634⟩,⟨Z1446,(R (R Z4866 u8 8) u36 36),Z1446,Z1446⟩,⟨(R u37 Z2294 37),Z5751,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z3117 57),(R Z7087 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z901,Z4168,Z901,Z901⟩,⟨(R u91 Z1584 91),(R Z5156 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2435,(R Z5998 u104 104),Z2435,Z2435⟩,⟨Z3258,Z7233,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3293,(R (R Z7298 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z936,Z4248,Z936,Z936⟩,⟨Z1634,Z5190,Z1634,Z1634⟩,⟨(R u121 Z2529 121),(R (R Z6235 u16 16) u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z183,Z3467,(R (R Z7459 u16 16) u80 80),Z183⟩,⟨(R u21 Z1152 21),(R Z4516 u36 36),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1896 101),(R Z5404 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6624 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z499,Z3707,Z7703,Z499⟩,⟨Z1354,(R Z4778 u8 8),Z1354,Z1354⟩,⟨Z2161,Z5602,Z2161,Z2161⟩,⟨(R u121 Z2945 121),Z6854,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z678,Z3883,Z678,Z678⟩,⟨Z1506,(R Z4942 u36 36),Z1506,Z1506⟩,⟨Z2348,(R (R Z5783 u36 36) u56 56),Z2348,Z2348⟩,⟨Z3175,Z7135,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z35,Z3310,Z7341,Z35⟩,⟨(R u52 Z999 52),Z4312,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z5273 u36 36) u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2577,(R (R Z6312 u16 16) u80 80),Z2577,Z2577⟩⟩,⟨⟨(R (R u70 (R Z297 u69 69) 70) u86 86),Z3546,(R (R Z7488 u16 16) u80 80),(R (R u70 (R Z297 u69 69) 70) u86 86)⟩,⟨(R Z1198 u85 85),(R Z4580 u36 36),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1969 37),(R Z5432 u86 86),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2806,Z6755,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z546 91),Z3750,(R Z7773 u104 104),(R u91 Z546 91)⟩,⟨(R u91 Z1385 91),(R (R Z4801 u8 8) u86 86),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2255 108),Z5661,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2977 121),Z7044,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z735,(R Z4044 u8 8),Z735,Z735⟩,⟨Z1525,Z5074,Z1525,Z1525⟩,⟨Z2381,Z5841,Z2381,Z2381⟩,⟨Z3197,Z7165,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3341,(R (R Z7406 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R Z1037 u116 116),Z4376,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1763,(R Z5326 u86 86),Z1763,Z1763⟩,⟨Z2620,(R (R Z6339 u16 16) u80 80),Z2620,Z2620⟩⟩,⟨⟨(R u70 Z380 70),Z3596,(R Z7541 u104 104),(R u70 Z380 70)⟩,⟨Z1236,Z4640,Z1236,Z1236⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z5466 u36 36) u86 86),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2854,(R (R Z6784 u16 16) u80 80),Z2854,Z2854⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3813,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u27 Z1403 27),(R Z4827 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2271 108),(R (R Z5713 u36 36) u56 56),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u52 Z3063 52),(R (R Z7072 u16 16) u80 80),(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨(R Z774 u80 80),Z4116,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1553,(R Z5093 u86 86),Z1553,Z1553⟩,⟨Z2417,(R Z5869 u56 56),Z2417,Z2417⟩,⟨Z3232,Z7203,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3418,(R (R Z7438 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4448,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u108 Z1853 108),(R Z5373 u36 36),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R u52 (R Z2673 u36 36) 52) u56 56),Z6392,(R (R u52 (R Z2673 u36 36) 52) u56 56),(R (R u52 (R Z2673 u36 36) 52) u56 56)⟩⟩,⟨⟨Z462,Z3642,(R Z7652 u104 104),Z462⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4700,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2138 u44 44),(R (R Z5499 u56 56) u86 86),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2924 57),Z6805,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z642 u5 5),Z3858,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u21 Z1461 21),(R Z4880 u8 8),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z2310 101),(R Z5759 u36 36),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3136 121),Z7093,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z907,Z4188,Z907,Z907⟩,⟨(R u91 Z1591 91),Z5163,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2449,(R (R Z6109 u16 16) u80 80),Z2449,Z2449⟩,⟨Z3263,(R Z7249 u104 104),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3298,(R (R Z7304 u16 16) u80 80),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z964 91),Z4264,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1645,(R Z5204 u56 56),Z1645,Z1645⟩,⟨(R u52 Z2544 52),(R (R Z6293 u16 16) u80 80),(R u52 Z2544 52),(R u52 Z2544 52)⟩⟩,⟨⟨Z187,Z3495,(R (R (R Z7465 u16 16) u80 80) u104 104),Z187⟩,⟨(R u21 Z1163 21),Z4532,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5412 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2781,Z6734,Z2781,Z2781⟩⟩,⟨⟨Z507,Z3715,Z7738,Z507⟩,⟨Z1358,(R Z4785 u8 8),Z1358,Z1358⟩,⟨(R Z2194 u44 44),Z5607,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2949 57),(R Z6862 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u70 Z702 70),Z3891,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1510,(R Z5038 u56 56),Z1510,Z1510⟩,⟨(R Z2354 u38 38),(R Z5787 u36 36),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3181,Z7140,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3314,(R Z7371 u104 104),(R u1 Z43 1)⟩,⟨(R u52 Z1005 52),(R Z4328 u86 86),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5303 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2587,(R (R Z6316 u16 16) u80 80),Z2587,Z2587⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3563,Z7507,(R (R Z322 u5 5) u8 8)⟩,⟨Z1203,Z4592,Z1203,Z1203⟩,⟨(R u37 Z1973 37),(R Z5441 u86 86),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2829 u56 56),(R (R Z6764 u16 16) u80 80),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3757,Z7784,(R u91 Z555 91)⟩,⟨(R u91 Z1390 91),(R (R Z4806 u8 8) u86 86),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2259 108),(R Z5669 u36 36),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2981 121),Z7050,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4060,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1532,Z5079,Z1532,Z1532⟩,⟨Z2392,(R Z5848 u56 56),Z2392,Z2392⟩,⟨Z3201,Z7182,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3357,(R (R Z7423 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R Z1041 u116 116),Z4396,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1788 u36 36),Z5346,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2641 u116 116),(R (R Z6343 u16 16) u80 80),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3613,Z7552,(R (R Z404 u80 80) u104 104)⟩,⟨Z1246,Z4656,Z1246,Z1246⟩,⟨(R u57 Z2076 57),(R (R Z5470 u36 36) u86 86),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2858,(R (R Z6790 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨Z605,Z3818,Z605,Z605⟩,⟨(R u91 Z1423 91),(R Z4847 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2275 108),Z5735,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3094 108),(R (R Z7077 u16 16) u80 80),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4132 u86 86),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1560 27),(R Z5128 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2424,Z5960,Z2424,Z2424⟩,⟨Z3237,(R Z7207 u104 104),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z141,Z3437,(R (R Z7443 u16 16) u80 80),Z141⟩,⟨(R u21 Z1100 21),Z4464,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1879 37),(R (R Z5378 u36 36) u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2714 37),Z6496,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z475,Z3661,(R Z7661 u104 104),Z475⟩,⟨Z1324,(R Z4716 u56 56),Z1324,Z1324⟩,⟨(R u108 Z2144 108),(R Z5506 u86 86),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2932 121),Z6829,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z647,Z3863,Z647,Z647⟩,⟨Z1477,(R Z4886 u8 8),Z1477,Z1477⟩,⟨(R u101 Z2317 101),(R (R Z5770 u36 36) u56 56),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3143 121),(R Z7110 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z913,Z4204,Z913,Z913⟩,⟨(R u91 Z1598 91),Z5171,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 Z2462 108),(R (R Z6174 u16 16) u80 80),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3268,Z7263,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3302,Z7310,(R u65 Z23 65)⟩,⟨(R u91 Z973 91),Z4280,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1654,(R Z5216 u86 86),Z1654,Z1654⟩,⟨(R u52 Z2553 52),(R (R Z6302 u16 16) u80 80),(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨Z191,Z3519,(R (R Z7476 u16 16) u80 80),Z191⟩,⟨Z1182,Z4548,Z1182,Z1182⟩,⟨(R u101 Z1939 101),Z5417,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2793,(R Z6740 u104 104),Z2793,Z2793⟩⟩,⟨⟨Z511,Z3722,(R Z7746 u104 104),Z511⟩,⟨(R u27 Z1377 27),(R (R Z4789 u8 8) u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2203 108),(R Z5634 u56 56),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2953 57),Z6875,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u70 Z706 70),(R Z3995 u8 8),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1514,Z5059,Z1514,Z1514⟩,⟨Z2368,Z5800,Z2368,Z2368⟩,⟨Z3186,(R Z7146 u104 104),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3319,Z7385,(R u65 Z63 65)⟩,⟨Z1016,(R Z4344 u86 86),Z1016,Z1016⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5316 u86 86),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2591 u116 116),(R (R (R Z6320 u16 16) u80 80) u104 104),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z332,Z3570,(R Z7523 u104 104),Z332⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4608 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1997 101),(R (R Z5450 u56 56) u86 86),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2834,(R Z6771 u104 104),Z2834,Z2834⟩⟩,⟨⟨Z565,Z3762,(R Z7805 u104 104),Z565⟩,⟨Z1394,(R (R Z4810 u8 8) u86 86),Z1394,Z1394⟩,⟨(R u108 Z2263 108),(R Z5689 u56 56),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7058,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z764,(R Z4084 u36 36),Z764,Z764⟩,⟨Z1542,(R Z5084 u56 56),Z1542,Z1542⟩,⟨Z2401,Z5852,Z2401,Z2401⟩,⟨Z3205,(R (R Z7191 u16 16) u80 80),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3385,(R (R Z7428 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u21 Z1047 21),Z4412,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨Z1811,(R Z5359 u56 56),Z1811,Z1811⟩,⟨Z2646,Z6358,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z415 1),Z3619,Z7558,(R u1 Z415 1)⟩,⟨(R Z1250 u86 86),Z4668,(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R u121 Z2102 121),(R Z5479 u86 86),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2900,Z6795,Z2900,Z2900⟩⟩,⟨⟨(R Z612 u80 80),Z3823,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1427 91),(R (R Z4862 u8 8) u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2284 37),(R Z5747 u56 56),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3106 57),Z7083,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z887,(R Z4152 u36 36),Z887,Z887⟩,⟨(R u27 Z1570 27),(R Z5151 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2431,(R (R Z5971 u16 16) u80 80),Z2431,Z2431⟩,⟨Z3246,Z7213,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3445,(R (R Z7448 u16 16) u80 80),(R (R Z164 u8 8) u36 36)⟩,⟨Z1108,Z4484,Z1108,Z1108⟩,⟨(R u37 Z1885 37),Z5383,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2732 101),Z6552,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z484,Z3668,Z7673,Z484⟩,⟨Z1344,Z4732,Z1344,Z1344⟩,⟨Z2152,(R Z5548 u36 36),Z2152,Z2152⟩,⟨(R u121 Z2936 121),Z6842,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z660,Z3873,Z660,Z660⟩,⟨(R Z1498 u85 85),(R Z4891 u8 8),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2329,(R Z5774 u36 36),Z2329,Z2329⟩,⟨Z3155,Z7118,Z3155,Z3155⟩⟩,⟨⟨Z925,Z4220,Z925,Z925⟩,⟨Z1617,Z5177,Z1617,Z1617⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6204 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3276,(R Z7271 u104 104),Z3276,Z3276⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3288 u56 56),(R (R Z7295 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z933,Z4236,Z933,Z933⟩,⟨(R Z1630 u16 16),Z5184,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u121 Z2519 121),Z6228,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z175,Z3462,(R (R Z7455 u16 16) u80 80),Z175⟩,⟨(R u21 Z1149 21),Z4504,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1892 101),Z5400,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2753,Z6580,Z2753,Z2753⟩⟩,⟨⟨Z492,Z3692,Z7695,Z492⟩,⟨Z1351,(R Z4766 u8 8),Z1351,Z1351⟩,⟨(R u108 Z2158 108),Z5587,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2942 121),(R Z6848 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z670 u69 69),Z3880,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1503,(R (R Z4899 u8 8) u56 56),Z1503,Z1503⟩,⟨Z2341,(R (R Z5779 u36 36) u56 56),Z2341,Z2341⟩,⟨Z3172,Z7131,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3307,Z7333,(R u65 Z32 65)⟩,⟨Z985,(R Z4300 u56 56),Z985,Z985⟩,⟨Z1659,(R Z5248 u36 36),Z1659,Z1659⟩,⟨Z2560,(R (R Z6309 u16 16) u80 80),Z2560,Z2560⟩⟩,⟨⟨(R (R u70 (R Z294 u69 69) 70) u86 86),Z3527,(R (R Z7482 u16 16) u80 80),(R (R u70 (R Z294 u69 69) 70) u86 86)⟩,⟨(R Z1195 u85 85),(R Z4568 u36 36),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1960 37),(R Z5429 u86 86),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2803 u86 86),Z6747,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u27 Z531 27),Z3746,Z7766,(R u27 Z531 27)⟩,⟨(R u91 Z1382 91),(R Z4796 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2252 108),(R Z5649 u56 56),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2974 121),Z7039,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u70 Z717 70),(R Z4024 u8 8),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1519,Z5070,Z1519,Z1519⟩,⟨Z2378,Z5829,Z2378,Z2378⟩,⟨Z3194,Z7160,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3331,(R (R Z7402 u16 16) u80 80),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1029,(R Z4360 u86 86),Z1029,Z1029⟩,⟨Z1760,(R (R Z5323 u56 56) u86 86),Z1760,Z1760⟩,⟨(R u52 Z2598 52),(R (R Z6332 u16 16) u80 80),(R u52 Z2598 52),(R u52 Z2598 52)⟩⟩,⟨⟨(R Z349 u69 69),Z3579,Z7533,(R Z349 u69 69)⟩,⟨Z1233,Z4628,Z1233,Z1233⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5461 u86 86),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2843,(R (R Z6781 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3799,(R Z7816 u104 104),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1399 27),(R (R Z4822 u8 8) u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2268 108),(R Z5702 u56 56),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7068 u16 16) u80 80),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4104,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1550 u86 86),(R Z5090 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2412,(R Z5857 u56 56),Z2412,Z2412⟩,⟨Z3210,(R (R Z7197 u16 16) u80 80),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3413,(R (R Z7434 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4432 u36 36),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1817,(R Z5369 u56 56),Z1817,Z1817⟩,⟨(R (R u52 (R Z2668 u36 36) 52) u56 56),(R Z6372 u104 104),(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R u52 (R Z2668 u36 36) 52) u56 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3637,Z7646,(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4688,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2126,(R Z5492 u86 86),Z2126,Z2126⟩,⟨(R (R Z2911 u104 104) u116 116),Z6801,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z637,Z3840,Z637,Z637⟩,⟨Z1447,(R (R Z4867 u8 8) u36 36),Z1447,Z1447⟩,⟨(R u37 Z2296 37),Z5752,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z3118 57),Z7089,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z904,(R Z4176 u56 56),Z904,Z904⟩,⟨(R u91 Z1585 91),Z5159,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2437,(R Z6000 u104 104),Z2437,Z2437⟩,⟨Z3259,Z7238,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3294,(R (R (R Z7299 u16 16) u80 80) u104 104),(R u1 Z15 1)⟩,⟨(R u27 Z941 27),Z4252,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1636,Z5191,Z1636,Z1636⟩,⟨(R u121 Z2532 121),(R (R Z6236 u16 16) u80 80),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z184,Z3488,(R (R Z7460 u16 16) u80 80),Z184⟩,⟨Z1158,Z4520,Z1158,Z1158⟩,⟨(R u101 Z1898 101),(R Z5408 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6628 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z501,Z3708,Z7721,Z501⟩,⟨Z1355,(R (R Z4780 u8 8) u56 56),Z1355,Z1355⟩,⟨Z2168,(R Z5604 u56 56),Z2168,Z2168⟩,⟨Z2946,(R Z6857 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z681,Z3885,Z681,Z681⟩,⟨Z1507,(R (R Z4962 u56 56) u86 86),Z1507,Z1507⟩,⟨(R Z2350 u38 38),(R (R Z5784 u36 36) u56 56),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3178,Z7136,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3311,Z7343,(R u1 Z37 1)⟩,⟨Z1000,(R Z4320 u86 86),Z1000,Z1000⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5274 u36 36),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2584,(R (R Z6313 u16 16) u80 80),Z2584,Z2584⟩⟩,⟨⟨(R (R u70 (R Z298 u69 69) 70) u86 86),Z3547,Z7502,(R (R u70 (R Z298 u69 69) 70) u86 86)⟩,⟨Z1199,(R Z4584 u36 36),Z1199,Z1199⟩,⟨(R u37 Z1970 37),(R Z5436 u86 86),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2821,(R Z6756 u104 104),Z2821,Z2821⟩⟩,⟨⟨(R u91 Z548 91),Z3752,(R Z7774 u104 104),(R u91 Z548 91)⟩,⟨(R u91 Z1387 91),(R (R Z4802 u8 8) u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2256 108),Z5662,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2978 121),(R Z7045 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z738,(R Z4048 u8 8),Z738,Z738⟩,⟨Z1527,Z5076,Z1527,Z1527⟩,⟨Z2382,(R Z5843 u56 56),Z2382,Z2382⟩,⟨Z3198,Z7166,Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z88,Z3351,(R (R Z7408 u16 16) u80 80),Z88⟩,⟨(R Z1038 u116 116),Z4380,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1765,(R Z5330 u36 36),Z1765,Z1765⟩,⟨Z2632,(R (R Z6340 u16 16) u80 80),Z2632,Z2632⟩⟩,⟨⟨(R u70 Z382 70),Z3598,(R Z7543 u104 104),(R u70 Z382 70)⟩,⟨Z1237,Z4644,Z1237,Z1237⟩,⟨Z2064,(R (R Z5467 u36 36) u86 86),Z2064,Z2064⟩,⟨Z2855,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2855,Z2855⟩⟩,⟨⟨Z593,Z3814,Z593,Z593⟩,⟨(R u27 Z1404 27),(R Z4838 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2272 108),(R Z5716 u36 36),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u52 Z3070 52),(R (R Z7073 u16 16) u80 80),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R Z775 u80 80),Z4120,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1554 27),(R Z5095 u86 86),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2418,(R Z5870 u56 56),Z2418,Z2418⟩,⟨Z3233,Z7204,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3432,(R (R Z7439 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u21 Z1096 21),Z4452,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u108 Z1859 108),(R Z5375 u36 36),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2700,(R Z6464 u104 104),Z2700,Z2700⟩⟩,⟨⟨Z463,Z3644,Z7654,Z463⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4704,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2140 u44 44),(R (R Z5503 u56 56) u86 86),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2929 57),Z6819,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z643 u5 5),Z3859,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u21 Z1467 21),(R Z4883 u8 8),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u101 Z2311 101),(R Z5760 u36 36),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3137 121),Z7094,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z908,Z4192,Z908,Z908⟩,⟨(R u91 Z1592 91),Z5165,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z6110 u16 16) u80 80),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3264,Z7251,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3299,(R (R Z7305 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u91 Z967 91),Z4268,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1647,(R Z5208 u86 86),Z1647,Z1647⟩,⟨Z2547,(R (R Z6294 u16 16) u80 80),Z2547,Z2547⟩⟩,⟨⟨Z188,Z3496,(R (R (R Z7466 u16 16) u80 80) u104 104),Z188⟩,⟨(R u21 Z1164 21),Z4536,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1936 101),(R Z5414 u56 56),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2784,Z6736,Z2784,Z2784⟩⟩,⟨⟨Z508,Z3716,(R Z7742 u104 104),Z508⟩,⟨(R u27 Z1363 27),(R Z4786 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2197 108),(R Z5611 u36 36),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2950 57),Z6869,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z703,(R Z3988 u8 8),Z703,Z703⟩,⟨Z1511,(R Z5053 u56 56),Z1511,Z1511⟩,⟨(R Z2355 u38 38),(R Z5788 u36 36),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3182,Z7142,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3315,(R Z7372 u104 104),(R u1 Z44 1)⟩,⟨(R u52 Z1008 52),(R (R Z4332 u36 36) u86 86),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5307 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2588 u116 116),(R (R (R Z6317 u16 16) u80 80) u104 104),(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3564,Z7512,(R (R Z323 u5 5) u8 8)⟩,⟨Z1206,Z4596,Z1206,Z1206⟩,⟨(R u37 Z1974 37),(R Z5443 u86 86),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2830 u56 56),Z6765,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3758,Z7785,(R u91 Z557 91)⟩,⟨(R u91 Z1391 91),(R (R Z4807 u8 8) u86 86),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2260 108),(R Z5670 u36 36),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2982 121),(R (R Z7053 u16 16) u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z749 u16 16),Z4072,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1536,Z5080,Z1536,Z1536⟩,⟨Z2394,(R Z5849 u56 56),Z2394,Z2394⟩,⟨Z3202,Z7183,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3359,(R (R Z7424 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u21 Z1043 21),Z4400,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z1791,Z5352,Z1791,Z1791⟩,⟨(R Z2642 u116 116),(R (R Z6344 u16 16) u80 80),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z406,Z3614,Z7554,Z406⟩,⟨Z1247,(R Z4659 u56 56),Z1247,Z1247⟩,⟨(R u121 Z2093 121),(R (R Z5472 u36 36) u86 86),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2887,(R (R Z6791 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨(R u108 Z606 108),Z3820,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1424 91),(R Z4852 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2276,Z5736,Z2276,Z2276⟩,⟨(R u108 Z3097 108),(R (R Z7079 u16 16) u80 80),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u65 Z866 65),Z4140,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1564 27),Z5135,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2427,Z5962,Z2427,Z2427⟩,⟨Z3239,Z7209,Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z149,Z3439,(R (R Z7444 u16 16) u80 80),Z149⟩,⟨(R u21 Z1102 21),Z4468,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1880 37),(R Z5379 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6500,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z478,Z3663,(R Z7662 u104 104),Z478⟩,⟨Z1329,(R Z4720 u56 56),Z1329,Z1329⟩,⟨(R u108 Z2145 108),(R Z5507 u86 86),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2933 121),Z6830,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z648,Z3864,Z648,Z648⟩,⟨(R Z1494 u85 85),(R Z4887 u8 8),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2320 101),(R Z5771 u36 36),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3144 121),Z7112,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z918,Z4208,Z918,Z918⟩,⟨Z1603,Z5172,Z1603,Z1603⟩,⟨Z2464,(R (R Z6176 u16 16) u80 80),Z2464,Z2464⟩,⟨Z3270,(R Z7266 u104 104),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3303,(R Z7312 u104 104),(R u65 Z25 65)⟩,⟨(R u91 Z977 91),Z4284,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1655 u80 80),(R (R Z5218 u56 56) u86 86),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u52 Z2554 52),(R (R Z6304 u16 16) u80 80),(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨Z192,Z3521,(R (R Z7477 u16 16) u80 80),Z192⟩,⟨Z1183,Z4552,Z1183,Z1183⟩,⟨(R u101 (R u70 Z1940 70) 101),(R Z5419 u86 86),(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,⟨Z2796,Z6742,Z2796,Z2796⟩⟩,⟨⟨Z512,Z3724,(R Z7747 u104 104),Z512⟩,⟨(R u91 Z1378 91),(R Z4792 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2205 108),Z5635,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2954 57),Z6877,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z707,(R Z3996 u8 8),Z707,Z707⟩,⟨Z1515,(R Z5063 u36 36),Z1515,Z1515⟩,⟨Z2371,Z5805,Z2371,Z2371⟩,⟨Z3187,(R Z7147 u104 104),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3321,Z7386,(R u65 Z64 65)⟩,⟨Z1018,(R Z4348 u86 86),Z1018,Z1018⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5317 u36 36) u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2592,(R (R Z6326 u16 16) u80 80),Z2592,Z2592⟩⟩,⟨⟨Z334,Z3572,Z7525,Z334⟩,⟨(R (R Z1225 u8 8) u56 56),Z4612,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z1998 101),(R Z5451 u86 86),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2837,Z6774,Z2837,Z2837⟩⟩,⟨⟨Z567,Z3763,(R Z7806 u104 104),Z567⟩,⟨(R u27 Z1395 27),(R Z4813 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2264 108),Z5690,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7060 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z765,Z4088,Z765,Z765⟩,⟨Z1545,Z5086,Z1545,Z1545⟩,⟨Z2403,(R Z5853 u56 56),Z2403,Z2403⟩,⟨Z3206,(R (R Z7192 u16 16) u80 80),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3386,(R (R Z7429 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u21 Z1051 21),Z4416,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1812,Z5361,Z1812,Z1812⟩,⟨(R u52 Z2649 52),Z6362,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3620,Z7564,(R u65 Z434 65)⟩,⟨(R Z1251 u86 86),Z4672,(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R u121 Z2106 121),(R Z5481 u86 86),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6796,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z618,Z3824,Z618,Z618⟩,⟨(R u91 Z1428 91),(R (R Z4863 u8 8) u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2285 37),(R Z5748 u56 56),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3110 57),Z7084,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z894,Z4156,Z894,Z894⟩,⟨(R u27 Z1571 27),(R Z5152 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2432,(R (R Z5972 u16 16) u80 80),Z2432,Z2432⟩,⟨Z3251,Z7214,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3446,(R (R Z7450 u16 16) u80 80),(R (R Z166 u8 8) u36 36)⟩,⟨Z1110,Z4488,Z1110,Z1110⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5388,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2734 101),Z6558,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z485,Z3670,Z7675,Z485⟩,⟨Z1345,(R Z4751 u8 8),Z1345,Z1345⟩,⟨(R u108 Z2154 108),(R Z5550 u36 36),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2938 121),Z6843,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z665 u69 69),Z3874,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1499 u85 85),(R (R Z4894 u8 8) u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2330,(R (R Z5775 u36 36) u56 56),Z2330,Z2330⟩,⟨Z3158,Z7119,Z3158,Z3158⟩⟩,⟨⟨Z929,Z4224,Z929,Z929⟩,⟨Z1621,Z5178,Z1621,Z1621⟩,⟨Z2488,Z6209,Z2488,Z2488⟩,⟨Z3277,Z7278,Z3277,Z3277⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42537 ok42537)
