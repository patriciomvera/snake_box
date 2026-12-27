import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s38090 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 53328528793629) (lf 1116999922454822970) (lf 53328528793629) (lf 53328528793629)) (node (lf 581699) (lf 1117024664285020260) (lf 581699) (lf 581699)) (node (lf 131407143297191) (lf 107762072190996) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1188972293469052934) (lf 3391803) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 15503532199) (lf 98966515908636) (lf 15503532199) (lf 15503532199)) (node (lf 6375989319) (lf 127552476479496) (lf 6375989319) (lf 6375989319)) (node (lf 132507057823917) (lf 96767761055776) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117108257235077) (lf 3178861) (lf 117108257235077) (lf 117108257235077)) (node (lf 97318524477583) (lf 16644636792) (lf 97318524477583) (lf 97318524477583)) (node (lf 8255135771) (lf 8707655913298387664908) (lf 8255135771) (lf 8255135771)) (node (lf 8121131061) (lf 1622086) (lf 8121131061) (lf 8121131061))) (node (node (lf 1286173) (lf 15301959780) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 8412670146501176623132) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 8191147080333092323342) (lf 1843297) (lf 1843297)) (node (lf 139104664527069) (lf 140753058660456) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1204359) (lf 3244303) (lf 1204359) (lf 1204359)) (node (lf 106113677910169) (lf 123158725681248) (lf 106113677910169) (lf 106113677910169)) (node (lf 8412670172895966150788) (lf 8707493781512778776584) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108608659657) (lf 8707854076080038838292) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1269899) (lf 3162439) (lf 1269899) (lf 1269899)) (node (lf 11342766217) (lf 13423067166) (lf 11342766217) (lf 11342766217)) (node (lf 14295916691) (lf 8191345235418162102280) (lf 14295916691) (lf 14295916691)) (node (lf 69826438291503) (lf 8707745996286051516448) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429659287) (lf 3506547) (lf 14429659287) (lf 14429659287)) (node (lf 35737416622121) (lf 16107995236) (lf 35737416622121) (lf 35737416622121)) (node (lf 68725718605909) (lf 8117459182130410602508) (lf 68725718605909) (lf 68725718605909)) (node (lf 16443416757) (lf 130857453863016) (lf 16443416757) (lf 16443416757))) (node (node (lf 121506572230805) (lf 954870333587488792) (lf 121506572230805) (lf 121506572230805)) (node (lf 137451705688218) (lf 1135039057962696732) (lf 137451705688218) (lf 137451705688218)) (node (lf 1153045214564941984) (lf 8707745986390446866446) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 140204578824415) (lf 8781713156148537688168) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 9463472261) (lf 3359007) (lf 9463472261) (lf 9463472261)) (node (lf 1368227) (lf 1026943873429831776) (lf 1368227) (lf 1368227)) (node (lf 128106595131529) (lf 6493920521460625080328) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855486620552901755048) (lf 8707655920994969059354) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 86871016292486) (lf 3375445) (lf 86871016292486) (lf 86871016292486)) (node (lf 3154485283) (lf 13423181868) (lf 3154485283) (lf 3154485283)) (node (lf 134705007206597) (lf 78074720927756) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144046262788374702) (lf 8781713116566119088160) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 88520954929301) (lf 3539325) (lf 88520954929301) (lf 88520954929301)) (node (lf 1080961229026328744) (lf 6346436651858344083484) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 139103322218653) (lf 9445732841830971326476) (lf 139103322218653) (lf 139103322218653)) (node (lf 140754200363192) (lf 8781641078763290329156) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 52229017165839) (lf 1134992877333479452) (lf 52229017165839) (lf 52229017165839)) (node (lf 17114341567) (lf 8265006130714777223212) (lf 17114341567) (lf 17114341567)) (node (lf 13134604257418583777378) (lf 8781641049076476379150) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 70926889590849))) (node (node (node (lf 2617368583) (lf 3457325) (lf 2617368583) (lf 2617368583)) (node (lf 15369412741) (lf 138554572824700) (lf 15369412741) (lf 15369412741)) (node (lf 1925315) (lf 87970057289736) (lf 1925315) (lf 1925315)) (node (lf 16040943843) (lf 108861986488346) (lf 16040943843) (lf 16040943843))) (node (node (lf 29139004497941) (lf 3342687) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906250925) (lf 123157785346106) (lf 15906250925) (lf 15906250925)) (node (lf 118211661586583) (lf 84671790792716) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153054011731804336) (lf 140749300564016) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 32437673615379) (lf 11543863340) (lf 32437673615379) (lf 32437673615379)) (node (lf 1564857) (lf 9371720694350722990108) (lf 1564857) (lf 1564857)) (node (lf 105784551419033653416149022) (lf 8117261024846317568014) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16846250171) (lf 8781650087062056714310) (lf 16846250171) (lf 16846250171))) (node (node (lf 87421577519247) (lf 878307492130979886) (lf 87421577519247) (lf 87421577519247)) (node (lf 96718788228421268019740704) (lf 1117024661869101120) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15906676933) (lf 8560009907512451268628) (lf 15906676933) (lf 15906676933)) (lf 141304224555201)))) (node (node (node (node (lf 155655) (lf 3211529) (lf 155655) (lf 155655)) (node (lf 35736342732825) (lf 1008911878976176192) (lf 35736342732825) (lf 35736342732825)) (node (lf 1859779) (lf 1144050660901109880) (lf 1859779) (lf 1859779)) (node (lf 1071984270166769830) (lf 8707745989688981749780) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 92919001325701) (lf 3350935) (lf 92919001325701) (lf 92919001325701)) (node (lf 15503581351) (lf 116558702215196) (lf 15503581351) (lf 15503581351)) (node (lf 6375989263) (lf 8117450172732132589576) (lf 6375989263) (lf 6375989263)) (node (lf 139104127590605) (lf 108862389141536) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7822122132367603810436) (lf 3342701) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 131403519221903) (lf 16107864148) (lf 131403519221903) (lf 131403519221903)) (node (lf 16846135515) (lf 1146892) (lf 16846135515) (lf 16846135515)) (node (lf 7852564565) (lf 1802332) (lf 7852564565) (lf 7852564565))) (node (node (lf 15944730714125) (lf 1966147) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526441) (lf 9371909845535072895004) (lf 12953526441) (lf 12953526441)) (node (lf 6510338081) (lf 107761669537806) (lf 6510338081) (lf 6510338081)) (node (lf 1139548161054703836) (lf 8560289170271767347292) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1335435) (lf 3227925) (lf 1335435) (lf 1335435)) (node (lf 123705863938201) (lf 16107765955) (lf 123705863938201) (lf 123705863938201)) (node (lf 12027736546106338197510) (lf 5682236760618164142088) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835915977) (lf 9445732846229017837588) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 147337511141389) (lf 3162443) (lf 147337511141389) (lf 147337511141389)) (node (lf 128104447402121) (lf 16107421726) (lf 128104447402121) (lf 128104447402121)) (node (lf 8043744303020015894674) (lf 8560289124092278980616) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13503584176538181550126) (lf 122056528871456) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14429708439) (lf 3408249) (lf 14429708439) (lf 14429708439)) (node (lf 1369129474381430824) (lf 136354877866086) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 53332555767837) (lf 120955675049996) (lf 53332555767837) (lf 53332555767837)) (node (lf 1693423836756607080) (lf 8191246189211708604484) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 121506840682637) (lf 878294296783290396) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362592303) (lf 9372080982320913285148) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 8117459183229922230286) (lf 15504023779) (lf 15504023779)) (lf 1153061709118554302))) (node (node (node (lf 10000375941) (lf 3326241) (lf 10000375941) (lf 10000375941)) (node (lf 15369314467) (lf 1117015865977405536) (lf 15369314467) (lf 15369314467)) (node (lf 1044945627757707400) (lf 8191020976244990836744) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1925227) (lf 120956614574106) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 3359063) (lf 1204243) (lf 1204243)) (node (lf 7181033507) (lf 136350985551916) (lf 7181033507) (lf 7181033507)) (node (lf 1098999269653364932) (lf 6493920523659648335884) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419363565) (lf 7305793455477668479024) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 101715631349909) (lf 3441023) (lf 101715631349909) (lf 101715631349909)) (node (lf 1482805) (lf 8486258964412544385052) (lf 1482805) (lf 1482805)) (node (lf 9298167940976811344028) (lf 5682263785514463297550) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8389615707) (lf 8781650085962545086532) (lf 8389615707) (lf 8389615707))) (node (node (lf 52228882882575) (lf 1135014319085289502) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819226783) (lf 9298167914032467279916) (lf 12819226783) (lf 12819226783)) (node (lf 15638241507) (lf 8707908115977032499214) (lf 15638241507) (lf 15638241507)) (lf 14167680482238421270592))) (node (node (node (lf 10134560903) (lf 3326257) (lf 10134560903) (lf 10134560903)) (node (lf 1026919682362589316) (lf 1135043458626453624) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 1053962173263921290) (lf 8707583853505326350344) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 68726792478765) (lf 127553684439066) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 83417800140907063963435012) (lf 3539297) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 139650460008506) (lf 1433647) (lf 1433647)) (node (lf 118211594469526) (lf 87970325725196) (lf 118211594469526) (lf 118211594469526)) (node (lf 1666398940121808978) (lf 8781641067768174051376) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 120407194837147) (lf 13087703092) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564823) (lf 9297942725255005323292) (lf 1564823) (lf 1564823)) (node (lf 140202833862871) (lf 6493974567954688507918) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889607277) (lf 9445804931310846591046) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 122608365592731) (lf 131954482987054) (lf 122608365592731) (lf 122608365592731)) (node (lf 141300197744801) (lf 131956832010342) (lf 141300197744801) (lf 141300197744801)) (node (lf 57731273482311) (lf 8117360107336654782484) (lf 57731273482311) (lf 57731273482311)) (lf 141303419248833)))) (node (node (node (node (lf 548899) (lf 3178765) (lf 548899) (lf 548899)) (node (lf 10625612834976808796184) (lf 131954483134528) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1459221259480481796) (lf 5903588682303826657288) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 57731273498665) (lf 8781541973183208931348) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 756688309476966532) (lf 3522881) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26940786663433) (lf 126454307012636) (lf 26940786663433) (lf 26940786663433)) (node (lf 2752590) (lf 8781532959386884407304) (lf 2752590) (lf 2752590)) (node (lf 9298240007368016167116) (lf 127554087092256) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7822230220957885309060) (lf 3285391) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1071961176731410598) (lf 136353804124246) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967070875) (lf 7305793435686459179020) (lf 14967070875) (lf 14967070875)) (node (lf 16712114405) (lf 1949806) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129505521685) (lf 16912572540) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622825) (lf 9298167905236374257692) (lf 16711622825) (lf 16711622825)) (node (lf 8657838113) (lf 127552879132686) (lf 8657838113) (lf 8657838113)) (node (lf 14093889002893577404510) (lf 8707908158857985982556) (lf 14093889002893577404510) (lf 14093889002893577404510)))) (node (node (node (lf 1597603) (lf 3408153) (lf 1597603) (lf 1597603)) (node (lf 1008894837821505688) (lf 131955624009812) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 127007083520135) (lf 78074452492296) (lf 127007083520135) (lf 127007083520135)) (node (lf 132506789388457) (lf 7231844337501482516506) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 918828891447050372) (lf 3293515) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12416524425) (lf 102265856147496) (lf 12416524425) (lf 12416524425)) (node (lf 64327672045637) (lf 8781695088973470040072) (lf 64327672045637) (lf 64327672045637)) (node (lf 140203907735783) (lf 140748226822176) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13745439023113) (lf 3506553) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751783081) (lf 138555109113976) (lf 106114751783081) (lf 106114751783081)) (node (lf 12839366271999406669852) (lf 130851279847436) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1693423836756508728) (lf 122058944790596) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 990879889489084556) (lf 954848892238331932) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4228341791) (lf 900814494748737576) (lf 4228341791) (lf 4228341791)) (node (lf 8634112179769926238370) (lf 122055320911886) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 2105473))) (node (node (node (lf 13221666949) (lf 3457321) (lf 13221666949) (lf 13221666949)) (node (lf 12148121769) (lf 1144037463741677664) (lf 12148121769) (lf 12148121769)) (node (lf 876623) (lf 84671522357256) (lf 876623) (lf 876623)) (node (lf 893035) (lf 7305793443383040573466) (lf 893035) (lf 893035))) (node (node (lf 10403094675) (lf 3490135) (lf 10403094675) (lf 10403094675)) (node (lf 1342130966965370914) (lf 16107552814) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 9003002017000365523092) (lf 8117234002149041668108) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419363505) (lf 8707746005082144538672) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 720660063086346376) (lf 10201686040) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1387172460663054356) (lf 6862963500321660567580) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 1826911) (lf 81373390077966) (lf 1826911) (lf 1826911)) (node (lf 8255135803) (lf 8781713136357328388164) (lf 8255135803) (lf 8255135803))) (node (node (lf 88521357615247) (lf 109964250382376) (lf 88521357615247) (lf 88521357615247)) (node (lf 1581121) (lf 8412670162993851039802) (lf 1581121) (lf 1581121)) (node (lf 134706081112293) (lf 84672327663636) (lf 134706081112293) (lf 134706081112293)) (lf 141304358969537))) (node (node (node (lf 11208351879) (lf 3506485) (lf 11208351879) (lf 11208351879)) (node (lf 3154452519) (lf 1144052856904466556) (lf 3154452519) (lf 3154452519)) (node (lf 15906611405) (lf 8117360100739585015816) (lf 15906611405) (lf 15906611405)) (node (lf 1639378441399517228) (lf 8191345245313766752282) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 99516071190675) (lf 3539301) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 136352327729216) (lf 7449485359) (lf 7449485359)) (node (lf 6376104027) (lf 8707583855704349605900) (lf 6376104027) (lf 6376104027)) (node (lf 2056419) (lf 8781695110963702595632) (lf 2056419) (lf 2056419))) (node (node (lf 102815008776339) (lf 13087801408) (lf 102815008776339) (lf 102815008776339)) (node (lf 3825639449) (lf 9371783744745506291740) (lf 3825639449) (lf 3825639449)) (node (lf 122610245099679) (lf 8117288046444081840142) (lf 122610245099679) (lf 122610245099679)) (node (lf 14020102025499227619436) (lf 130856648556636) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 8191075032088930599054) (lf 109964250480692) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 141300197630113) (lf 139654084493438) (lf 141300197630113) (lf 141300197630113)) (node (lf 13208364209916567371814) (lf 8781442893991406600212) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 9482770506746634698944)))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 1204357) (lf 1204357)) (node (lf 10625756967207516209176) (lf 1144019867797536832) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8412670172896167502018) (lf 76974940848136) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1621353597059760168) (lf 129752305074196) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 900812294652502150) (lf 3227973) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 10920940896786848227366) (lf 139648446742556) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 6107603027) (lf 122054918258696) (lf 6107603027) (lf 6107603027)) (node (lf 9298226494919463764140) (lf 107762877497376) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5838725143) (lf 3359091) (lf 5838725143) (lf 5838725143)) (node (lf 1071961176664227982) (lf 136354475212896) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1810525) (lf 8707745985290935238668) (lf 1810525) (lf 1810525)) (node (lf 16980549845) (lf 129757136912476) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521223397525) (lf 878287699444989976) (lf 88521223397525) (lf 88521223397525)) (node (lf 1414197357364863002) (lf 9371972895929856196636) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 141302345490593) (lf 107761669537806) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358985951) (lf 8707908159957497610334) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 4630585349) (lf 3162395) (lf 4630585349) (lf 4630585349)) (node (lf 1008911880453062808) (lf 131955758227542) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1035945575395639430) (lf 8707502788712033533960) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803241) (lf 7231916395095520575514) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1216014782356905990) (lf 3244369) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 128105521225897) (lf 126455112319016) (lf 128105521225897) (lf 128105521225897)) (node (lf 12544308434414017740820) (lf 5903597691702104670220) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140203773485231) (lf 9445723845626832846880) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10330320810210796666888) (lf 3375485) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 132504104607917) (lf 8264852999531353325596) (lf 132504104607917) (lf 132504104607917)) (node (lf 139103053766869) (lf 8781641047976964751372) (lf 139103053766869) (lf 139103053766869)) (node (lf 140754200461544) (lf 140750642741316) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 18144022454287) (lf 1035935127148740636) (lf 18144022454287) (lf 18144022454287)) (node (lf 8523341855) (lf 1080989266169593896) (lf 8523341855) (lf 8523341855)) (node (lf 64328745951333) (lf 140747018862606) (lf 64328745951333) (lf 64328745951333)) (lf 70927023808609))) (node (node (node (lf 1543577607) (lf 3244331) (lf 1543577607) (lf 1543577607)) (node (lf 15369412777) (lf 1117019164512288870) (lf 15369412777) (lf 15369412777)) (node (lf 1794253) (lf 8707556831907562078216) (lf 1794253) (lf 1794253)) (node (lf 1007723) (lf 8560172040397571784730) (lf 1007723) (lf 1007723))) (node (node (lf 945840594210685075) (lf 3277149) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 7315234829) (lf 123157382692916) (lf 7315234829) (lf 7315234829)) (node (lf 52232641372183) (lf 8781316788803793485836) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303419314353) (lf 122057602613296) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 828750302635262088) (lf 10604339230) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 134152768102548) (lf 8412490002516081475612) (lf 134152768102548) (lf 134152768102548)) (node (lf 69825364451415) (lf 6493947546356924235790) (lf 69825364451415) (lf 69825364451415)) (node (lf 16980598971) (lf 129755660517446) (lf 16980598971) (lf 16980598971))) (node (node (lf 122606352326807) (lf 1135014319756378152) (lf 122606352326807) (lf 122606352326807)) (node (lf 11806208975238511067168) (lf 1080987068756918336) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16443580645) (lf 8781343814799604269076) (lf 16443580645) (lf 16443580645)) (lf 141304224751857))) (node (node (node (lf 7305658333200028598407) (lf 3424567) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6912598055) (lf 86871887822876) (lf 6912598055) (lf 6912598055)) (node (lf 647239) (lf 108860778528776) (lf 647239) (lf 647239)) (node (lf 139104127639781) (lf 9445723842328297963546) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 117110136283283) (lf 3457383) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154436111) (lf 14362935382) (lf 3154436111) (lf 3154436111)) (node (lf 6376087635) (lf 7305703363693911605260) (lf 6376087635) (lf 6376087635)) (node (lf 2007157) (lf 127556503011396) (lf 2007157) (lf 2007157))) (node (node (lf 8043492070650799079562) (lf 14362894422) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120705081) (lf 1035937875927810076) (lf 8120705081) (lf 8120705081)) (node (lf 1008928926708973726) (lf 7231916388498450808846) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 139105067180253) (lf 130856782774366) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8191210140077751713934) (lf 109964250529850) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231053472) (lf 9298276029010826690656) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 131407277777095) (lf 120956211920916) (lf 131407277777095) (lf 131407277777095)) (lf 3195139))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 35736342749209) (lf 1135014320964337722) (lf 35736342749209) (lf 35736342749209)) (node (lf 1614019) (lf 1117024664419237990) (lf 1614019) (lf 1614019)) (node (lf 1071984270166999238) (lf 8117450179329202356244) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1188972293469052932) (lf 3440955) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11745419427) (lf 102265050841116) (lf 11745419427) (lf 11745419427)) (node (lf 7449731143) (lf 129751499767816) (lf 7449731143) (lf 7449731143)) (node (lf 139104396091597) (lf 8560081971703559094304) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117110136316053) (lf 3195245) (lf 117110136316053) (lf 117110136316053)) (node (lf 131403519221927) (lf 16913072252) (lf 131403519221927) (lf 131403519221927)) (node (lf 104576584825608357357961242) (lf 8781442889593360089100) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389566565) (lf 120959567364166) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143888236565) (lf 15302418532) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622761) (lf 1080980469271134236) (lf 12416622761) (lf 12416622761)) (node (lf 6510338141) (lf 8560081961807954444302) (lf 6510338141) (lf 6510338141)) (node (lf 1153060609606975724) (lf 130857722298476) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1335431) (lf 3326223) (lf 1335431) (lf 1335431)) (node (lf 123705863954585) (lf 125357748936804) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630279) (lf 8781280757807751200776) (lf 1630279) (lf 1630279)) (node (lf 128108608659625) (lf 8781641052375011262484) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1155085) (lf 3211591) (lf 1155085) (lf 1155085)) (node (lf 15637749927) (lf 116558836432926) (lf 15637749927) (lf 15637749927)) (node (lf 14698602707) (lf 8560280116893024223240) (lf 14698602707) (lf 14698602707)) (node (lf 13503584176538450182222) (lf 8781532972581023940640) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10671546515) (lf 3539315) (lf 10671546515) (lf 10671546515)) (node (lf 35737416605737) (lf 138553766936676) (lf 35737416605737) (lf 35737416605737)) (node (lf 51133398294557) (lf 8191246158425383026700) (lf 51133398294557) (lf 51133398294557)) (node (lf 9298276040562678857908) (lf 130857722298476) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 121506572230797) (lf 131954482806808) (lf 121506572230797) (lf 121506572230797)) (node (lf 16778748058) (lf 1144046257217454108) (lf 16778748058) (lf 16778748058)) (node (lf 140752589668512) (lf 8781532962685419290638) (lf 140752589668512) (lf 140752589668512)) (lf 140204578824383))) (node (node (node (lf 10000343173) (lf 3440927) (lf 10000343173) (lf 10000343173)) (node (lf 1859747) (lf 131956428857440) (lf 1859747) (lf 1859747)) (node (lf 127556839325892) (lf 81372987424776) (lf 127556839325892) (lf 127556839325892)) (node (lf 9150634525732254580904) (lf 8781442897289941483546) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 95667109314694) (lf 3391829) (lf 95667109314694) (lf 95667109314694)) (node (lf 3959808045) (lf 123156845821996) (lf 3959808045) (lf 3959808045)) (node (lf 121510330671253) (lf 8117206980551277395980) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144046262788341934) (lf 108863462883376) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 84122774184073) (lf 3359103) (lf 84122774184073) (lf 84122774184073)) (node (lf 1080969475564880044) (lf 900812294920142876) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 139103053717661) (lf 8707908114877520871436) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056315) (lf 9445723865418042146884) (lf 2056315) (lf 2056315))) (node (node (lf 17044242358287) (lf 1135014318951071772) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325103) (lf 1035937877001551916) (lf 12819325103) (lf 12819325103)) (node (lf 13134604255219359170628) (lf 8707863079980758712334) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 70926889394241))) (node (node (node (lf 4764852231) (lf 3178801) (lf 4764852231) (lf 4764852231)) (node (lf 810742502202294404) (lf 139654083993726) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 1925339) (lf 8117288043145546956808) (lf 1925339) (lf 1925339)) (node (lf 16846282987) (lf 8117459189826991996954) (lf 16846282987) (lf 16846282987))) (node (node (lf 46731190542357) (lf 3440993) (lf 46731190542357) (lf 46731190542357)) (node (lf 130304007577741) (lf 16107651130) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609976533143) (lf 8559982881516640485388) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153054011597586608) (lf 8191345257408394657840) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 10404368998033204142098) (lf 13087637548) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1515687) (lf 900815593455075356) (lf 1515687) (lf 1515687)) (node (lf 105785658228184424664121374) (lf 8191048001141289992206) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16846119099) (lf 9445732873716808532038) (lf 16846119099) (lf 16846119099))) (node (node (lf 122606218076311) (lf 1026927929101942830) (lf 122606218076311) (lf 122606218076311)) (node (lf 11806492703664302850080) (lf 1135039060378615872) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 16443547845) (lf 8707583860102396117012) (lf 16443547845) (lf 16443547845)) (lf 141303956250849)))) (node (node (node (node (lf 286727) (lf 3227913) (lf 286727) (lf 286727)) (node (lf 53328528777241) (lf 1008913531800387648) (lf 53328528777241) (lf 53328528777241)) (node (lf 1613893) (lf 1144052859924365436) (lf 1613893) (lf 1613893)) (node (lf 1071983720075411622) (lf 8781532965983954173972) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 110511187370117) (lf 3375425) (lf 110511187370117) (lf 110511187370117)) (node (lf 15503515783) (lf 117658213859356) (lf 15503515783) (lf 15503515783)) (node (lf 7449731087) (lf 8191237149027105013768) (lf 7449731087) (lf 7449731087)) (node (lf 139104127590573) (lf 1310752) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822230220957885309074) (lf 3162479) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 131403384938639) (lf 138552693194836) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832853147) (lf 120955675049996) (lf 14832853147) (lf 14832853147)) (node (lf 7852564533) (lf 1818718) (lf 7852564533) (lf 7852564533))) (node (node (lf 51129237069845) (lf 1966275) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526425) (lf 8412724189696705167388) (lf 12953526425) (lf 12953526425)) (node (lf 70925010329633) (lf 108861181181966) (lf 70925010329633) (lf 70925010329633)) (node (lf 1153060609204256988) (lf 8707863122861712195676) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1597579) (lf 3277077) (lf 1597579) (lf 1597579)) (node (lf 123708011454621) (lf 136352865214584) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821735768159698950) (lf 6493893499862860808200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608430249) (lf 8707908119275567382548) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1206988891270258692) (lf 3195211) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 12416589993) (lf 136350046027806) (lf 12416589993) (lf 12416589993)) (node (lf 1744981) (lf 8707863076682223829000) (lf 1744981) (lf 1744981)) (node (lf 132507192090855) (lf 127554087092256) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14429642887) (lf 3424633) (lf 14429642887) (lf 14429642887)) (node (lf 1369129474381414440) (lf 16644964472) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 68725987057693) (lf 122055186694156) (lf 68725987057693) (lf 68725987057693)) (node (lf 13872528070710125199416) (lf 8781541999571487998020) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 121506572181645) (lf 878297595318222876) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592287) (lf 7822176178857304195102) (lf 4362592287) (lf 4362592287)) (node (lf 15772459235) (lf 8781541969884674048014) (lf 15772459235) (lf 15772459235)) (lf 1153061709118423230))) (node (node (node (lf 1155205) (lf 3375401) (lf 1155205) (lf 1155205)) (node (lf 12148121763) (lf 1135030260728823904) (lf 12148121763) (lf 12148121763)) (node (lf 127556839325832) (lf 8559955857719852957704) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449976939) (lf 127553684439066) (lf 7449976939) (lf 7449976939))) (node (node (lf 1812111379) (lf 3408215) (lf 1812111379) (lf 1812111379)) (node (lf 1342130966160048162) (lf 139649520484396) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 990909030104334484) (lf 81373255860236) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192107185) (lf 107763951239216) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 101715094446217) (lf 3506559) (lf 101715094446217) (lf 101715094446217)) (node (lf 169328549208084) (lf 1080956280014962716) (lf 169328549208084) (lf 169328549208084)) (node (lf 9298167940976811278492) (lf 6493920524759159963662) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8389615675) (lf 9445732872617296904260) (lf 8389615675) (lf 8389615675))) (node (node (lf 86441664369572614550798358) (lf 1144021518340046878) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325167) (lf 1135039059036438572) (lf 17114325167) (lf 17114325167)) (node (lf 130307497681093) (lf 8781695092272004923406) (lf 130307497681093) (lf 130307497681093)) (lf 141304359002353))) (node (node (node (lf 11208302727) (lf 3375413) (lf 11208302727) (lf 11208302727)) (node (lf 1026919682631024772) (lf 1144050654123114616) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 14832738501) (lf 9445453616455050592264) (lf 14832738501) (lf 14832738501)) (node (lf 68726792429613) (lf 129752707727386) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 83418980732527781374738436) (lf 3375461) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719399) (lf 13423345728) (lf 3288719399) (lf 3288719399)) (node (lf 122060220711062) (lf 87970325725196) (lf 122060220711062) (lf 122060220711062)) (node (lf 2056437) (lf 8707863098672456384560) (lf 2056437) (lf 2056437))) (node (node (lf 102814874558611) (lf 12483387450) (lf 102814874558611) (lf 102814874558611)) (node (lf 1368215) (lf 8264979100320919928860) (lf 1368215) (lf 1368215)) (node (lf 123710025162911) (lf 87970459942926) (lf 123710025162911) (lf 123710025162911)) (node (lf 68727732019293) (lf 122060555403356) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 122606218043535) (lf 1116999921649516590) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115288670369) (lf 1117019164847833190) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616135) (lf 8191147083631627206676) (lf 61029942616135) (lf 61029942616135)) (lf 9482770506747171700960)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10625756950164884652056) (lf 1116998270033264704) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11953940565910645915652) (lf 76974940848136) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66527500754985) (lf 120956211920916) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 900803497552822404) (lf 3547567) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 31339370061833) (lf 16107405340) (lf 31339370061833) (lf 31339370061833)) (node (lf 22549364814) (lf 8191246156226359771144) (lf 22549364814) (lf 22549364814)) (node (lf 9298240007368016167084) (lf 129753110380576) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1237015) (lf 3309935) (lf 1237015) (lf 1237015)) (node (lf 1071953480082833550) (lf 139652339056726) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698569883) (lf 107761535320076) (lf 14698569883) (lf 14698569883)) (node (lf 16712114389) (lf 2097280) (lf 16712114389) (lf 16712114389))) (node (node (lf 51129505521677) (lf 16913031292) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711622809) (lf 9371954881531346681884) (lf 16711622809) (lf 16711622809)) (node (lf 12987084341976450695200) (lf 129751902421006) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 14093889002893577404478) (lf 8781695135152958406748) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 7158066364012550996100) (lf 3473689) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8265006124671624773784) (lf 1117009268907638868) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 963880284776317062) (lf 8117206978352254140424) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835899593) (lf 87971265249306) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918828892453707914) (lf 3342667) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 15637881001) (lf 13423149096) (lf 15637881001) (lf 15637881001)) (node (lf 51132995510293) (lf 8781713103371979554824) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192058031) (lf 8191345248612301635616) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 18143619768329) (lf 3539321) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030849705) (lf 139654620758136) (lf 132503030849705) (lf 132503030849705)) (node (lf 12839492374438441861148) (lf 140746884644876) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141303956283625) (lf 127556503011396) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 990878240020267148) (lf 954870333855924252) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523341883) (lf 900822191330246696) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 127552879132686) (lf 1876069) (lf 1876069)) (lf 70927023841401))) (node (node (node (lf 1613957) (lf 3522857) (lf 1613957) (lf 1613957)) (node (lf 11611218053) (lf 131956697751652) (lf 11611218053) (lf 11611218053)) (node (lf 876635) (lf 7231817306008113594376) (lf 876635) (lf 876635)) (node (lf 7449960547) (lf 107762474844186) (lf 7449960547) (lf 7449960547))) (node (node (lf 14161191059) (lf 3539287) (lf 14161191059) (lf 14161191059)) (node (lf 1417261) (lf 136351119769646) (lf 1417261) (lf 1417261)) (node (lf 1098999269653250196) (lf 8191020978444014092300) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303419347177) (lf 8781532981377116962864) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 828750302635278484) (lf 13087473688) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12416622741) (lf 900814493943431196) (lf 12416622741) (lf 12416622741)) (node (lf 69825498701911) (lf 8117234003248553295886) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114833147) (lf 9445804930211334963268) (lf 17114833147) (lf 17114833147))) (node (node (lf 105014166282395) (lf 954870334661230632) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356162593) (lf 8486457139288823463994) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307766132933) (lf 7231817312605183361044) (lf 130307766132933) (lf 130307766132933)) (lf 141304358904033))) (node (node (node (lf 13355835527) (lf 3522869) (lf 13355835527) (lf 13355835527)) (node (lf 6912548903) (lf 85772107743256) (lf 6912548903) (lf 6912548903)) (node (lf 14832738445) (lf 8560081958509419560968) (lf 14832738445) (lf 14832738445)) (node (lf 13429788191944845590572) (lf 8560280126788628873242) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 117108257235091) (lf 3359079) (lf 117108257235091) (lf 117108257235091)) (node (lf 26941189316623) (lf 138551351017536) (lf 26941189316623) (lf 26941189316623)) (node (lf 6241869907) (lf 8781370831999322030092) (lf 6241869907) (lf 6241869907)) (node (lf 2056403) (lf 108864805060676) (lf 2056403) (lf 2056403))) (node (node (lf 120407194820755) (lf 1638539) (lf 120407194820755) (lf 120407194820755)) (node (lf 8120639541) (lf 954873082634993692) (lf 8120639541) (lf 8120639541)) (node (lf 140202699612319) (lf 8560009904213916385294) (lf 140202699612319) (lf 140202699612319)) (node (lf 14020102025499227619420) (lf 140752253354076) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 8191210140627843104918) (lf 954870335466537012) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 869299194036617376) (lf 1117024664016584800) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13208337187768711561254) (lf 107762072190996) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 9482770504547611443392)))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 1335429) (lf 1335429)) (node (lf 88521357631641) (lf 1144021520621748288) (lf 88521357631641) (lf 88521357631641)) (node (lf 7822338331541218279556) (lf 8117197971152999383048) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1621361843598311464) (lf 130851816718356) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 900812294652502148) (lf 3260741) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 10920940896786378440712) (lf 92369580261406) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 6107619411) (lf 129751499767816) (lf 6107619411) (lf 6107619411)) (node (lf 9298240007367613317292) (lf 8117450185926272122912) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10268893331) (lf 3391859) (lf 10268893331) (lf 10268893331)) (node (lf 1450033) (lf 138553498501216) (lf 1450033) (lf 1450033)) (node (lf 53332555817045) (lf 8781532961585907662860) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980549813) (lf 130856648556636) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521223397517) (lf 878300893584719896) (lf 88521223397517) (lf 88521223397517)) (node (lf 138001528610971) (lf 1080990364875931676) (lf 138001528610971) (lf 138001528610971)) (node (lf 141302345474209) (lf 8117450176030667472910) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358887647) (lf 9445777922907221852254) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1409392645) (lf 3195163) (lf 1409392645) (lf 1409392645)) (node (lf 1335331) (lf 1117010368419266646) (lf 1335331) (lf 1335331)) (node (lf 128106595147973) (lf 9445372551661757775880) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789159081) (lf 96767358402586) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1216014783430647814) (lf 3260753) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 128104984289417) (lf 16107503656) (lf 128104984289417) (lf 128104984289417)) (node (lf 121510330785989) (lf 6493893502061884063756) (lf 121510330785989) (lf 121510330785989)) (node (lf 140203773452463) (lf 8707863089876363362336) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10330428900450345598996) (lf 3391869) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132504104607913) (lf 8412426952121298173980) (lf 132504104607913) (lf 132504104607913)) (node (lf 123709890928845) (lf 9445723834631716569100) (lf 123709890928845) (lf 123709890928845)) (node (lf 1153058410180968632) (lf 8191345268403510935620) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 52229017165851) (lf 131951865454620) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953575611) (lf 1080990365681238056) (lf 12953575611) (lf 12953575611)) (node (lf 59930430971973) (lf 8191345238716696985614) (lf 59930430971973) (lf 59930430971973)) (lf 70927023808577))) (node (node (node (lf 2617319431) (lf 3260715) (lf 2617319431) (lf 2617319431)) (node (lf 15369314437) (lf 1135033563021803622) (lf 15369314437) (lf 15369314437)) (node (lf 1925325) (lf 8781343808202534502408) (lf 1925325) (lf 1925325)) (node (lf 16040960235) (lf 8707745992987516633114) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 3342685) (lf 1220629) (lf 1220629)) (node (lf 59926672416781) (lf 16107601972) (lf 59926672416781) (lf 59926672416781)) (node (lf 1540282755446358038) (lf 6493947545257412608012) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 1153054011731837160) (lf 127555160834096) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1269787) (lf 13087522846) (lf 1269787) (lf 1269787)) (node (lf 516153) (lf 1080958479038251036) (lf 516153) (lf 516153)) (node (lf 52232909938719) (lf 84671925010446) (lf 52232909938719) (lf 52232909938719)) (node (lf 17114816747) (lf 130855172161606) (lf 17114816747) (lf 17114816747))) (node (node (lf 105014166282383) (lf 131952939196460) (lf 105014166282383) (lf 105014166282383)) (node (lf 11806492703664705568816) (lf 9150593972437638709312) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15638241477) (lf 87970862596116) (lf 15638241477) (lf 15638241477)) (lf 141304224751809))) (node (node (node (lf 1122313) (lf 3473719) (lf 1122313) (lf 1122313)) (node (lf 11342766243) (lf 92369446043676) (lf 11342766243) (lf 11342766243)) (node (lf 778319) (lf 1114120) (lf 778319) (lf 778319)) (node (lf 139104127639725) (lf 8707908122574102265882) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516339658901) (lf 3506535) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243471) (lf 15034024032) (lf 4228243471) (lf 4228243471)) (node (lf 8255168603) (lf 96766418878476) (lf 8255168603) (lf 8255168603)) (node (lf 8389599349) (lf 129755526299716) (lf 8389599349) (lf 8389599349))) (node (node (lf 8043618172539944263818) (lf 15033524320) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3825541145) (lf 131954818383900) (lf 3825541145) (lf 3825541145)) (node (lf 1144037465621479582) (lf 7305703364793423233038) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 141304224719085) (lf 140752387571806) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1318945) (lf 954865384912748602) (lf 1318945) (lf 1318945)) (node (lf 9445602264933327044768) (lf 9372063005305799114848) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407277777063) (lf 127553281785876) (lf 131407277777063) (lf 131407277777063)) (lf 3227907))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 53328528793625) (lf 1144016569262653498) (lf 53328528793625) (lf 53328528793625)) (node (lf 1630403) (lf 1144046262183510118) (lf 1630403) (lf 1630403)) (node (lf 1071984270166999206) (lf 8191237155624174780436) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 92919001325703) (lf 3506491) (lf 92919001325703) (lf 92919001325703)) (node (lf 15503515811) (lf 105563585773596) (lf 15503515811) (lf 15503515811)) (node (lf 5302181903) (lf 130851011411976) (lf 5302181903) (lf 5302181903)) (node (lf 139104396091565) (lf 8781442900588476366880) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117110136348821) (lf 3244397) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015240155279) (lf 17047289982) (lf 105015240155279) (lf 105015240155279)) (node (lf 14967087323) (lf 107761535320076) (lf 14967087323) (lf 14967087323)) (node (lf 8389566549) (lf 122059079008326) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143888236557) (lf 15436636262) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622745) (lf 9150539909450900865052) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051105) (lf 8707655914397899292686) (lf 53332690051105) (lf 53332690051105)) (node (lf 1153060609606975708) (lf 140753327095916) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1597575) (lf 3358995) (lf 1597575) (lf 1597575)) (node (lf 123708011454623) (lf 126457260564582) (lf 123708011454623) (lf 123708011454623)) (node (lf 12027736550504854511682) (lf 9445363544462503018504) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132506789404873) (lf 8560289130689348747284) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 147336437276676) (lf 3227975) (lf 147336437276676) (lf 147336437276676)) (node (lf 97318121824393) (lf 117658348077086) (lf 97318121824393) (lf 97318121824393)) (node (lf 14430134419) (lf 8707854069482969071624) (lf 14430134419) (lf 14430134419)) (node (lf 13503516619794991923246) (lf 108862389141536) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14429642899) (lf 3252619) (lf 14429642899) (lf 14429642899)) (node (lf 1369121227842879528) (lf 139653278580836) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 68725718605853) (lf 8781541968785162420236) (lf 68725718605853) (lf 68725718605853)) (node (lf 2039929) (lf 108864805060676) (lf 2039929) (lf 2039929))) (node (node (lf 88521223348365) (lf 1116999920173121560) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564735) (lf 9298275991627431346204) (lf 1564735) (lf 1564735)) (node (lf 140752589652128) (lf 9445615749340171108366) (lf 140752589652128) (lf 140752589652128)) (lf 140203773386943))) (node (node (node (lf 1122437) (lf 3490079) (lf 1122437) (lf 1122437)) (node (lf 11611218083) (lf 131956429316192) (lf 11611218083) (lf 11611218083)) (node (lf 110514207752328) (lf 81372987424776) (lf 110514207752328) (lf 110514207752328)) (node (lf 9150666052579047833768) (lf 107762474844186) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 95668115988618) (lf 3473749) (lf 95668115988618) (lf 95668115988618)) (node (lf 7181017123) (lf 126455380754476) (lf 7181017123) (lf 7181017123)) (node (lf 134705007206549) (lf 8559928838321111941132) (lf 134705007206549) (lf 134705007206549)) (node (lf 1144045712696983726) (lf 1441840) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 88520954929289) (lf 3383707) (lf 88520954929289) (lf 88520954929289)) (node (lf 1080969475564880040) (lf 8264898035527627112476) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 9298167940976811344076) (lf 8781695091172493295628) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8523849851) (lf 8560289157077627813956) (lf 8523849851) (lf 8523849851))) (node (node (lf 34636696870927) (lf 131954482855966) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325087) (lf 1117002670294368300) (lf 12819325087) (lf 12819325087)) (node (lf 130307766132963) (lf 8781650056275731136526) (lf 130307766132963) (lf 130307766132963)) (lf 70926620958785))) (node (node (node (lf 4764917767) (lf 3211569) (lf 4764917767) (lf 4764917767)) (node (lf 1026919682631073954) (lf 139654084452478) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 1794187) (lf 8191075019440519381000) (lf 1794187) (lf 1794187)) (node (lf 1126030764565946594) (lf 120956614574106) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 46732801155093) (lf 3490145) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218125) (lf 136351925076026) (lf 15906218125) (lf 15906218125)) (node (lf 122060220809414) (lf 8781343810401557757964) (lf 122060220809414) (lf 122060220809414)) (node (lf 1007715) (lf 8560280138883256778800) (lf 1007715) (lf 1007715))) (node (node (lf 87421711769747) (lf 11678081070) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515671) (lf 8412499009715336232988) (lf 1515671) (lf 1515671)) (node (lf 140202833862875) (lf 8707556835206096961550) (lf 140202833862875) (lf 140202833862875)) (node (lf 9372081034554964132026) (lf 8707908146763358076998) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 105014032031887) (lf 1035935128356700206) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115691323553) (lf 131955758268502) (lf 106115691323553) (lf 106115691323553)) (node (lf 9003074085041039229124) (lf 7231916391796985692180) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 141303956250817)))) (node (node (node (node (lf 548871) (lf 3293449) (lf 548871) (lf 548871)) (node (lf 53330676293661) (lf 1035935129564659776) (lf 53330676293661) (lf 53330676293661)) (node (lf 1459221260487139394) (lf 5460866824533992112136) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1908841) (lf 9445615752638705991700) (lf 1908841) (lf 1908841))) (node (node (lf 110512261111941) (lf 3408193) (lf 110512261111941) (lf 110512261111941)) (node (lf 8486285992611741450374) (lf 123155772080156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 22549364814) (lf 8560172030501967134728) (lf 22549364814) (lf 22549364814)) (node (lf 130307497500845) (lf 120957017227296) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7822230218758660702340) (lf 3211631) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 131404458745999) (lf 123159664394326) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967070931) (lf 127552744914956) (lf 14967070931) (lf 14967070931)) (node (lf 7852433461) (lf 1900648) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129237069837) (lf 16644137080) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711688377) (lf 1080987066340999196) (lf 16711688377) (lf 16711688377)) (node (lf 8657838173) (lf 1163278) (lf 8657838173) (lf 8657838173)) (node (lf 2089087) (lf 8781650099156684619868) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3326229) (lf 1335443) (lf 1335443)) (node (lf 123708011454617) (lf 138551888470140) (lf 123708011454617) (lf 123708011454617)) (node (lf 127008023060679) (lf 78074452492296) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803301) (lf 8781713109969049321492) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 774704907278172292) (lf 3244363) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879653513) (lf 138549069316126) (lf 11879653513) (lf 11879653513)) (node (lf 51132995625029) (lf 8781650052977196253192) (lf 51132995625029) (lf 51132995625029)) (node (lf 140203907735787) (lf 129753110380576) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7895918115861830975622) (lf 3449251) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783085) (lf 16913399932) (lf 106114751783085) (lf 106114751783085)) (node (lf 68725718556701) (lf 127552744914956) (lf 68725718556701) (lf 68725718556701)) (node (lf 1693423836756607032) (lf 9445624786226239815748) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 720662262378037388) (lf 109961632899100) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8523358271) (lf 131954818400286) (lf 8523358271) (lf 8523358271)) (node (lf 15772475619) (lf 9445624756539425865742) (lf 15772475619) (lf 15772475619)) (lf 1153061708313116862))) (node (node (node (lf 13221601413) (lf 3408169) (lf 13221601413) (lf 13221601413)) (node (lf 15369347235) (lf 1135030264486920288) (lf 15369347235) (lf 15369347235)) (node (lf 127556839309448) (lf 8707529810309797806088) (lf 127556839309448) (lf 127556839309448)) (node (lf 7315742819) (lf 129752707727386) (lf 7315742819) (lf 7315742819))) (node (node (lf 10109185061857406386195) (lf 3424599) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 1342130966965370924) (lf 13423198254) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1098999269653364884) (lf 7231790286609372577804) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303419363561) (lf 8117450194722365145136) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 101715631349897) (lf 3309953) (lf 101715631349897) (lf 101715631349897)) (node (lf 169332575764533) (lf 9150341751067296202780) (lf 169332575764533) (lf 169332575764533)) (node (lf 9298154428528259072156) (lf 81373390077966) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8523833435) (lf 8707908145663846449220) (lf 8523833435) (lf 8523833435))) (node (node (lf 86441664369572614550765582) (lf 878297596123529256) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325151) (lf 1035937877941076026) (lf 17114325151) (lf 17114325151)) (node (lf 15906676963) (lf 8781713106670514438158) (lf 15906676963) (lf 15906676963)) (lf 141304359002337))) (node (node (node (lf 13355786375) (lf 3391797) (lf 13355786375) (lf 13355786375)) (node (lf 1026919682631073924) (lf 1144050657881211000) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 15906480325) (lf 7231916385199915925512) (lf 15906480325) (lf 15906480325)) (node (lf 1639378441399517284) (lf 130852219371546) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 83418980840616371656237060) (lf 3391845) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4228259887) (lf 123158187999296) (lf 4228259887) (lf 4228259887)) (node (lf 999917328870719638) (lf 8191075021639542636556) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007267) (lf 8781650074967428808752) (lf 2007267) (lf 2007267))) (node (node (lf 120407060603027) (lf 13087752250) (lf 120407060603027) (lf 120407060603027)) (node (lf 104465954029718) (lf 8412553052910864777244) (lf 104465954029718) (lf 104465954029718)) (node (lf 140202833862815) (lf 7231844330904412749838) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889492573) (lf 127558113624156) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 122608365592719) (lf 1135014320159031342) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197695665) (lf 136355549610104) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808365639) (lf 8560081965106489327636) (lf 61029808365639) (lf 61029808365639)) (lf 9482770506747171700928)))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 1106053) (lf 1106053)) (node (lf 10625756967207516225564) (lf 1116999922857476160) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 125907840344261) (lf 7231754255613330292744) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500738601) (lf 122055723565076) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 900812293645844612) (lf 3178821) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 57727649128457) (lf 136349911810076) (lf 57727649128457) (lf 57727649128457)) (node (lf 2752608) (lf 8781541966586139164680) (lf 2752608) (lf 2752608)) (node (lf 8855504637150434525356) (lf 130852622024736) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2080579607) (lf 3342703) (lf 2080579607) (lf 2080579607)) (node (lf 1071961176731410574) (lf 125359358771296) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16846119067) (lf 8191237151226128269324) (lf 16846119067) (lf 16846119067)) (node (lf 16712114357) (lf 122060555403356) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129237020685) (lf 17046790270) (lf 51129237020685) (lf 51129237020685)) (node (lf 9150449853405299277976) (lf 8486529180390187106332) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 141302345490653) (lf 130851414065166) (lf 141302345490653) (lf 141302345490653)) (node (lf 14093889002893577273406) (lf 9445777921807710224476) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 872488965) (lf 3490073) (lf 872488965) (lf 872488965)) (node (lf 1008911880453079196) (lf 1135023663659057236) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1035937878814244998) (lf 8190993954647226564616) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835899561) (lf 8560009910810986151962) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7527046286980775231620) (lf 3178833) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15637749897) (lf 123156577386536) (lf 15637749897) (lf 15637749897)) (node (lf 64327135043605) (lf 9445804897225986129928) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735727) (lf 8560280130087163756576) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 18143619751945) (lf 3187075) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607919) (lf 139654889193596) (lf 132504104607919) (lf 132504104607919)) (node (lf 12839492374438441811996) (lf 8191345237617185357836) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 136905641238713) (lf 129755526299716) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 990879889489035404) (lf 1008892087766876188) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4228243487) (lf 7822257249148155150376) (lf 4228243487) (lf 4228243487)) (node (lf 57731139264581) (lf 129751902421006) (lf 57731139264581) (lf 57731139264581)) (lf 70927023841377))) (node (node (node (lf 1105927) (lf 3162411) (lf 1105927) (lf 1105927)) (node (lf 15369347241) (lf 1135032463510175844) (lf 15369347241) (lf 15369347241)) (node (lf 1486246157188972610) (lf 84671522357256) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8255299691) (lf 8117450182627737239578) (lf 8255299691) (lf 8255299691))) (node (node (lf 10403111059) (lf 3359067) (lf 10403111059) (lf 10403111059)) (node (lf 3288702989) (lf 138550143057966) (lf 3288702989) (lf 3288702989)) (node (lf 1761367) (lf 8559955859918876213260) (lf 1761367) (lf 1761367)) (node (lf 132507057856689) (lf 108863462883376) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 828746454143238280) (lf 10470121500) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16443187381) (lf 7822194192156302082076) (lf 16443187381) (lf 16443187381)) (node (lf 53332690001951) (lf 8559955861018387841038) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980599019) (lf 120959567364166) (lf 16980599019) (lf 16980599019))) (node (node (lf 122606352326811) (lf 131954482937896) (lf 122606352326811) (lf 122606352326811)) (node (lf 70922862534705) (lf 9150539925943575281722) (lf 70922862534705) (lf 70922862534705)) (node (lf 15906709733) (lf 84672327663636) (lf 15906709733) (lf 15906709733)) (lf 141304358904001))) (node (node (node (lf 13355901063) (lf 3359031) (lf 13355901063) (lf 13355901063)) (node (lf 3154436131) (lf 13423018008) (lf 3154436131) (lf 3154436131)) (node (lf 15906480269) (lf 8707655911099364409352) (lf 15906480269) (lf 15906480269)) (node (lf 132507057873125) (lf 8707854079378573721626) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 99516339626131) (lf 3408231) (lf 99516339626131) (lf 99516339626131)) (node (lf 34637904994319) (lf 139650862661696) (lf 34637904994319) (lf 34637904994319)) (node (lf 8255152219) (lf 96766418878476) (lf 8255152219) (lf 8255152219)) (node (lf 1859795) (lf 1605700) (lf 1859795) (lf 1859795))) (node (node (lf 120409073901723) (lf 1638595) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362543145) (lf 1008916278163537948) (lf 4362543145) (lf 4362543145)) (node (lf 140202699579551) (lf 8707583856803861233678) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224768237) (lf 127558247841886) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 8191210140627843104910) (lf 131954483036212) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1153027620231119024) (lf 1135039062526099552) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407277777123) (lf 108861583835156) (lf 131407277777123) (lf 131407277777123)) (lf 9482761497348356702400)))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 1597573) (lf 1597573)) (node (lf 106113677910173) (lf 116561655914580) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412634141899923931268) (lf 8190984947447971807240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404901) (lf 140747421515796) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1155211) (lf 3293509) (lf 1155211) (lf 1155211)) (node (lf 89464347826477860678582280) (lf 95668115193886) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14430150867) (lf 130851011411976) (lf 14430150867) (lf 14430150867)) (node (lf 1957999) (lf 8191237162221244547104) (lf 1957999) (lf 1957999))) (node (node (lf 10671562903) (lf 3424627) (lf 10671562903) (lf 10671562903)) (node (lf 26941189365801) (lf 139653010145376) (lf 26941189365801) (lf 26941189365801)) (node (lf 68725987057755) (lf 9445615748240659480588) (lf 68725987057755) (lf 68725987057755)) (node (lf 16443547861) (lf 129757271130206) (lf 16443547861) (lf 16443547861))) (node (node (lf 121506840682651) (lf 878307490654584856) (lf 121506840682651) (lf 121506840682651)) (node (lf 12752216218) (lf 9150620974244193681436) (lf 12752216218) (lf 12752216218)) (node (lf 140752589668572) (lf 8191237152325639897102) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358887615) (lf 8781713150650979549278) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630618117) (lf 3277083) (lf 4630618117) (lf 4630618117)) (node (lf 319523) (lf 1135024766928781398) (lf 319523) (lf 319523)) (node (lf 110514274869385) (lf 5682263782215928414216) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835670185) (lf 8117360110635189665818) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1216014783430770703) (lf 3293521) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 128105521160329) (lf 136350717116456) (lf 128105521160329) (lf 128105521160329)) (node (lf 121510330785941) (lf 78074720927756) (lf 121510330785941) (lf 121510330785941)) (node (lf 1144046262788374758) (lf 9445732852826087604256) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10330428896601853558792) (lf 3416479) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 864788446912544936) (lf 9297870667660967264284) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 139103322218709) (lf 8560289126291302236172) (lf 139103322218709) (lf 139103322218709)) (node (lf 140754200461496) (lf 8560280149878373056580) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 18144022421519) (lf 1116978478823964700) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575599) (lf 1117024660258488360) (lf 12953575599) (lf 12953575599)) (node (lf 64328477483077) (lf 8560280120191559106574) (lf 64328477483077) (lf 64328477483077)) (lf 70927023611969))) (node (node (node (lf 4764803079) (lf 3309867) (lf 4764803079) (lf 4764803079)) (node (lf 12148121733) (lf 136355549110392) (lf 12148121733) (lf 12148121733)) (node (lf 1679499) (lf 87970057289736) (lf 1679499) (lf 1679499)) (node (lf 15906726115) (lf 8781532969282489057306) (lf 15906726115) (lf 15906726115))) (node (node (lf 15944596496403) (lf 3162463) (lf 15944596496403) (lf 15944596496403)) (node (lf 1351139265060642828) (lf 13423296570) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 1540278906820018198) (lf 84671790792716) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 1085498367919587504) (lf 129754184122416) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 32437673631771) (lf 11275427880) (lf 32437673631771) (lf 32437673631771)) (node (lf 466967) (lf 9150359765465805717532) (lf 466967) (lf 466967)) (node (lf 69825364418591) (lf 7231817309306648477710) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816731) (lf 140750776959046) (lf 17114816731) (lf 17114816731))) (node (node (lf 122606352326799) (lf 1144008872681259052) (lf 122606352326799) (lf 122606352326799)) (node (lf 11806492703664705568800) (lf 9298167925027583557696) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 134706081079493) (lf 7231844334202947633172) (lf 134706081079493) (lf 134706081079493)) (lf 141304224686305))) (node (node (node (lf 1188963496369373188) (lf 3522871) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11745435815) (lf 94568469331996) (lf 11745435815) (lf 11745435815)) (node (lf 909391) (lf 120955406614536) (lf 909391) (lf 909391)) (node (lf 139104396091621) (lf 8781713113267584204826) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117108525703317) (lf 3539303) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468943) (lf 15436677222) (lf 7449468943) (lf 7449468943)) (node (lf 6376087579) (lf 8117360102938608271372) (lf 6376087579) (lf 6376087579)) (node (lf 8121131109) (lf 130855037943876) (lf 8121131109) (lf 8121131109))) (node (node (lf 8043618171440365453450) (lf 15033172035) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120639529) (lf 1117002669220626460) (lf 8120639529) (lf 8120639529)) (node (lf 1144037465621446814) (lf 96766553096206) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224719069) (lf 129757942218856) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 18144022470681) (lf 954870335869190202) (lf 18144022470681) (lf 18144022470681)) (node (lf 1153027619828400288) (lf 9372081019704308629600) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 128108608413863) (lf 130851816718356) (lf 128108608413863) (lf 128108608413863)) (lf 3252619))))) (node (node (node (node (node (lf 548869) (lf 3178761) (lf 548869) (lf 548869)) (node (lf 53330676293663) (lf 109964250579008) (lf 53330676293663) (lf 53330676293663)) (node (lf 1728707) (lf 1135043461646352504) (lf 1728707) (lf 1728707)) (node (lf 1044962122311188646) (lf 8560172037099036901396) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 110511187370119) (lf 3522875) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745419399) (lf 13423050780) (lf 11745419399) (lf 11745419399)) (node (lf 7449862223) (lf 107761266884616) (lf 7449862223) (lf 7449862223)) (node (lf 132507057627309) (lf 107762877497376) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 6641530511650192507012) (lf 3309933) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 131404458762415) (lf 123159530176596) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832853203) (lf 108861046964236) (lf 14832853203) (lf 14832853203)) (node (lf 8389566517) (lf 130855172161606) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129505521691) (lf 1966219) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622837) (lf 8265105201110486532124) (lf 16711622837) (lf 16711622837)) (node (lf 8657838175) (lf 8781442890692871716878) (lf 8657838175) (lf 8657838175)) (node (lf 1153060609606910172) (lf 140753461313646) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1204363) (lf 3195157) (lf 1204363) (lf 1204363)) (node (lf 106113677893785) (lf 16107765899) (lf 106113677893785) (lf 106113677893785)) (node (lf 12027664488512300269574) (lf 5460875831733246869512) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132506789404841) (lf 8781650059574266019860) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 147337511018500) (lf 3293511) (lf 147337511018500) (lf 147337511018500)) (node (lf 128104984289447) (lf 123155906297886) (lf 128104984289447) (lf 128104984289447)) (node (lf 14698569875) (lf 8781641045777941495816) (lf 14698569875) (lf 14698569875)) (node (lf 13503584176538449985582) (lf 120957017227296) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10671546503) (lf 3375481) (lf 10671546503) (lf 10671546503)) (node (lf 1369129474381430828) (lf 16108011622) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 68725987057749) (lf 9445624755439914237964) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926621122665) (lf 8117459212916736180292) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 121506840682645) (lf 756690508633669660) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362592315) (lf 9372062967922403770396) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 108861181181966) (lf 6913040483) (lf 6913040483)) (lf 1153061709118554334))) (node (node (node (lf 13221568645) (lf 3277089) (lf 13221568645) (lf 13221568645)) (node (lf 12148088995) (lf 1117015862219309152) (lf 12148088995) (lf 12148088995)) (node (lf 1044945627757707400) (lf 8117233999950018412552) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9150666052578913616040) (lf 1261594) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 783713206178758790) (lf 3490133) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3959808035) (lf 16107536428) (lf 3959808035) (lf 3959808035)) (node (lf 134704470204565) (lf 8781289767206029213708) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 129754184122416) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88520954912905) (lf 3408255) (lf 88520954912905) (lf 88520954912905)) (node (lf 1080969475564863656) (lf 8412471988117571960860) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8265136760400524181660) (lf 8781713105571002810380) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8389615723) (lf 8707863109667572662340) (lf 8389615723) (lf 8389615723))) (node (node (lf 52228882915343) (lf 1116999920575774750) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325179) (lf 9150593961442522431532) (lf 17114325179) (lf 17114325179)) (node (lf 128108474425541) (lf 9445732842930482954254) (lf 128108474425541) (lf 128108474425541)) (lf 14167680482238421467232))) (node (node (node (lf 9597689991) (lf 3309873) (lf 9597689991) (lf 9597689991)) (node (lf 1026915284316078212) (lf 1135043454868357240) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 1925259) (lf 8560009900915381501960) (lf 1925259) (lf 1925259)) (node (lf 1941613) (lf 122056126218266) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 3514795) (lf 46732801187861) (lf 46732801187861)) (node (lf 129754184654988) (lf 138550948364346) (lf 129754184654988) (lf 129754184654988)) (node (lf 122060220809366) (lf 6493974566855176880140) (lf 122060220809366) (lf 122060220809366)) (node (lf 811091) (lf 8707854091473201627184) (lf 811091) (lf 811091))) (node (node (lf 102815008792731) (lf 13087653934) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564839) (lf 9150368772665060474908) (lf 1564839) (lf 1564839)) (node (lf 123710025195679) (lf 9445426598155821203470) (lf 123710025195679) (lf 123710025195679)) (node (lf 2072701) (lf 8781713137456840015942) (lf 2072701) (lf 2072701))) (node (node (lf 122606218076303) (lf 131953073414190) (lf 122606218076303) (lf 122606218076303)) (node (lf 141300197744817) (lf 131956697792612) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892455) (lf 96766955749396) (lf 1892455) (lf 1892455)) (lf 141303956119745)))) (node (node (node (node (lf 286739) (lf 3326217) (lf 286739) (lf 286739)) (node (lf 53330676293657) (lf 131954281373760) (lf 53330676293657) (lf 53330676293657)) (node (lf 1459212463387459588) (lf 5682227753418909384712) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66527500755045) (lf 108861583835156) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 110512261243017) (lf 3440961) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 125354795368476) (lf 1384489) (lf 1384489)) (node (lf 22549364814) (lf 8707745983091911983112) (lf 22549364814) (lf 22549364814)) (node (lf 139104127393965) (lf 122056528871456) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7822230220957683957892) (lf 3244399) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 855780697969049742) (lf 16107880534) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16846151899) (lf 130851279847436) (lf 16846151899) (lf 16846151899)) (node (lf 16980582645) (lf 1933420) (lf 16980582645) (lf 16980582645))) (node (node (lf 18143888187405) (lf 16644595832) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416524441) (lf 9150593952646429409308) (lf 12416524441) (lf 12416524441)) (node (lf 6510321697) (lf 120955809267726) (lf 6510321697) (lf 6510321697)) (node (lf 70927023726687) (lf 9445732885811436437596) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1597587) (lf 3375385) (lf 1597587) (lf 1597587)) (node (lf 864779649745649816) (lf 139651400097918) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 118210990497927) (lf 7231763262812585050120) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789388489) (lf 87971265249306) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 918820095354028164) (lf 3260747) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 15637815465) (lf 139648580960286) (lf 15637815465) (lf 15637815465)) (node (lf 46734814781461) (lf 8707908112678497615880) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192090799) (lf 130852622024736) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1253401) (lf 3473785) (lf 1253401) (lf 1253401)) (node (lf 132503030849709) (lf 17047617662) (lf 132503030849709) (lf 132503030849709)) (node (lf 12839492374438441861204) (lf 129751768203276) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1693419988130267192) (lf 120959433146436) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 990879889489084564) (lf 109964250284060) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4228341807) (lf 9150539910550412492830) (lf 4228341807) (lf 4228341807)) (node (lf 15504007331) (lf 120955809267726) (lf 15504007331) (lf 15504007331)) (lf 1148555359906676926))) (node (node (node (lf 1220741) (lf 3424553) (lf 1220741) (lf 1220741)) (node (lf 15369412771) (lf 1144037459983581280) (lf 15369412771) (lf 15369412771)) (node (lf 745551) (lf 8781316786604770230280) (lf 745551) (lf 745551)) (node (lf 8255283307) (lf 130852219371546) (lf 8255283307) (lf 8255283307))) (node (node (lf 10134659219) (lf 3473751) (lf 10134659219) (lf 10134659219)) (node (lf 1342130966965354530) (lf 123156980039726) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1098995421161226388) (lf 81373255860236) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507192074417) (lf 8191237171017337569328) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6789122479188201341064) (lf 1138755) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1387172460663054356) (lf 6420241642551826022428) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 9298167940976408625308) (lf 7231790287708884205582) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8523833403) (lf 8781695121958818873412) (lf 8523833403) (lf 8523833403))) (node (node (lf 88521357615255) (lf 878307491728326696) (lf 88521357615255) (lf 88521357615255)) (node (lf 9371810785588751483038) (lf 131954818629690) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15369789637) (lf 6493947549655459119124) (lf 15369789637) (lf 15369789637)) (lf 141304359002305))) (node (node (node (lf 10134610055) (lf 3473717) (lf 10134610055) (lf 10134610055)) (node (lf 1368103) (lf 1144052853146370172) (lf 1368103) (lf 1368103)) (node (lf 13758931085) (lf 96766150443016) (lf 13758931085) (lf 13758931085)) (node (lf 1639370194860933164) (lf 140747824168986) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 86321931657363) (lf 3457381) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719375) (lf 16107700288) (lf 3288719375) (lf 3288719375)) (node (lf 1794139) (lf 8560009903114404757516) (lf 1794139) (lf 1794139)) (node (lf 2007251) (lf 8707908134668730171440) (lf 2007251) (lf 2007251))) (node (node (lf 120409073885339) (lf 12886040640) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362543157) (lf 9150422815860589019164) (lf 4362543157) (lf 4362543157)) (node (lf 140202699612375) (lf 87970459942926) (lf 140202699612375) (lf 140202699612375)) (node (lf 68727329366109) (lf 129757136912476) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7010483411371519295630) (lf 1144009972192886830) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 141300197695649) (lf 138554572865660) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029808136231) (lf 8707655917696434176020) (lf 61029808136231) (lf 61029808136231)) (lf 9482770506747171569856)))) (node (node (node (node (lf 1138821) (lf 3260685) (lf 1138821) (lf 1138821)) (node (lf 10625756967207516225560) (lf 1135012668542779456) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 125908377215173) (lf 7305541231908302716936) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621361843598311524) (lf 127553281785876) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 7379454317793297612932) (lf 3195205) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57728185999369) (lf 138548935098396) (lf 57728185999369) (lf 57728185999369)) (node (lf 5839167571) (lf 120955406614536) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368015970476) (lf 7305793446681575456800) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5838675991) (lf 3482023) (lf 5838675991) (lf 5838675991)) (node (lf 8781505959783715618958) (lf 16107962464) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9224371956933029675162) (lf 8560172032700990390284) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549861) (lf 127558113624156) (lf 16980549861) (lf 16980549861))) (node (node (lf 10478164982626875818004) (lf 17047249022) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1531963) (lf 9150611967044938924060) (lf 1531963) (lf 1531963)) (node (lf 123710025212065) (lf 7305793436785970806798) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358985967) (lf 8781713149551467921500) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1409359877) (lf 3522841) (lf 1409359877) (lf 1409359877)) (node (lf 1008911880453079192) (lf 1135023667417153620) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8486466154191170060422) (lf 8559928836122088685576) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803273) (lf 96767358402586) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1171471) (lf 3211601) (lf 1171471) (lf 1171471)) (node (lf 101716705222793) (lf 125355600674856) (lf 101716705222793) (lf 101716705222793)) (node (lf 12544308438262509879316) (lf 5460875833932270125068) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 131407411994799) (lf 8707854082677108604960) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 31338296188937) (lf 3219847) (lf 31338296188937) (lf 31338296188937)) (node (lf 106114751766697) (lf 7895918118056491204636) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709890978005) (lf 8560280119092047478796) (lf 123709890978005) (lf 123709890978005)) (node (lf 141303956185273) (lf 130855037943876) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1302559) (lf 1035913685531148316) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 131954818482216) (lf 8523341871) (lf 8523341871)) (node (lf 59930162520133) (lf 130851414065166) (lf 59930162520133) (lf 59930162520133)) (lf 70927023841345))) (node (node (node (lf 1006706695) (lf 3195179) (lf 1006706695) (lf 1006706695)) (node (lf 12148088965) (lf 131956831969382) (lf 12148088965) (lf 12148088965)) (node (lf 1679555) (lf 8191047997842755108872) (lf 1679555) (lf 1679555)) (node (lf 909419) (lf 8191237158922709663770) (lf 909419) (lf 909419))) (node (node (lf 14161240211) (lf 3195229) (lf 14161240211) (lf 14161240211)) (node (lf 7315267629) (lf 13423247412) (lf 7315267629) (lf 7315267629)) (node (lf 52232641470535) (lf 8707529812508821061644) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303419347121) (lf 120958090969136) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 828750302635278472) (lf 13087506460) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16443154581) (lf 8264916049926136627228) (lf 16443154581) (lf 16443154581)) (node (lf 69825498701855) (lf 8707529813608332689422) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980599003) (lf 122059079008326) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521357582479) (lf 1116999921246863400) (lf 88521357582479) (lf 88521357582479)) (node (lf 70922862469153) (lf 131954818678848) (lf 70922862469153) (lf 70922862469153)) (node (lf 134705812644037) (lf 8117261028144852451348) (lf 134705812644037) (lf 134705812644037)) (lf 141304358772929))) (node (node (node (lf 13356032135) (lf 3408183) (lf 13356032135) (lf 13356032135)) (node (lf 3154436103) (lf 16107372568) (lf 3154436103) (lf 3154436103)) (node (lf 1062970472097415308) (lf 107761266884616) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104396091627) (lf 8781641055673546145818) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117108525670547) (lf 3424615) (lf 117108525670547) (lf 117108525670547)) (node (lf 61026184060943) (lf 14228717652) (lf 61026184060943) (lf 61026184060943)) (node (lf 6241869851) (lf 7231916387398939181068) (lf 6241869851) (lf 6241869851)) (node (lf 137455329886418) (lf 120959433146436) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 6862900449933387776138) (lf 14228676692) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362543129) (lf 1026930676673052700) (lf 4362543129) (lf 4362543129)) (node (lf 1144037465621479638) (lf 9445453619753585475598) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304224768221) (lf 129757271130206) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 8191210140627843072142) (lf 1116999922052169780) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1153027620231119008) (lf 1144046261780856928) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 128108608643271) (lf 1212436) (lf 128108608643271) (lf 128108608643271)) (lf 3162371)))) (node (node (node (node (lf 1138823) (lf 3211535) (lf 1138823) (lf 1138823)) (node (lf 123705863954589) (lf 117661167542358) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412670170696942895236) (lf 8559919828922833928200) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835916005) (lf 8560280123490093989908) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1171595) (lf 3342661) (lf 1171595) (lf 1171595)) (node (lf 11879653543) (lf 102265185058846) (lf 11879653543) (lf 11879653543)) (node (lf 14698586323) (lf 140746616209416) (lf 14698586323) (lf 14698586323)) (node (lf 69826438324271) (lf 8560172043696106668064) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10268893319) (lf 3473779) (lf 10268893319) (lf 10268893319)) (node (lf 35737416622125) (lf 126459138850916) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332555816989) (lf 108861046964236) (lf 53332555816989) (lf 53332555816989)) (node (lf 16443547829) (lf 129757942218856) (lf 16443547829) (lf 16443547829))) (node (node (lf 86322065875085) (lf 109964250251288) (lf 86322065875085) (lf 86322065875085)) (node (lf 16778772667) (lf 1117024659453181980) (lf 16778772667) (lf 16778772667)) (node (lf 123709958095008) (lf 8560172033800502018062) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304358756543) (lf 9445804944504986124382) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 4630683653) (lf 3490077) (lf 4630683653) (lf 4630683653)) (node (lf 811043) (lf 1144031966183538774) (lf 811043) (lf 811043)) (node (lf 128106595147913) (lf 5903624711100845686792) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063144) (lf 8560081968405024210970) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 783713206178758790) (lf 3342673) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8560118009301034123400) (lf 138549740404776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 117112149942421) (lf 7305550241306580729868) (lf 117112149942421) (lf 117112149942421)) (node (lf 1080995317913796782) (lf 8707908125872637149216) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10330428900450345582600) (lf 3441021) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8855301943827497320616) (lf 9371657643955939688476) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 123709890928797) (lf 8781650055176219508748) (lf 123709890928797) (lf 123709890928797)) (node (lf 136905574121656) (lf 8707854102468317904964) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 34636831121423) (lf 1116999920441557020) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953575583) (lf 1080959579623637036) (lf 12953575583) (lf 12953575583)) (node (lf 64328745918533) (lf 8707854072781503954958) (lf 64328745918533) (lf 64328745918533)) (lf 70926889590881))) (node (node (node (lf 1543626759) (lf 3326251) (lf 1543626759) (lf 1543626759)) (node (lf 15369412781) (lf 136355549569144) (lf 15369412781) (lf 15369412781)) (node (lf 1794243) (lf 7231844327605877866504) (lf 1794243) (lf 1794243)) (node (lf 16846266603) (lf 9445615755937240875034) (lf 16846266603) (lf 16846266603))) (node (node (lf 46730922074131) (lf 3318163) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686285) (lf 116560715481146) (lf 11879686285) (lf 11879686285)) (node (lf 122609976631495) (lf 7231817308207136849932) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153054011731837104) (lf 130853695766576) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 50031738724379) (lf 13087604776) (lf 50031738724379) (lf 50031738724379)) (node (lf 1396149973103722518) (lf 9297933718055750565916) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 105785658228184424664186958) (lf 84671925010446) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114816699) (lf 8707854103567829532742) (lf 17114816699) (lf 17114816699))) (node (node (lf 122608365609119) (lf 878300895061114926) (lf 122608365609119) (lf 122608365609119)) (node (lf 11806492703664705503264) (lf 9371954901322555981888) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16443613413) (lf 87970862596116) (lf 16443613413) (lf 16443613413)) (lf 141304224686273))) (node (node (node (lf 1188972292462395396) (lf 3359035) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11342766215) (lf 95667980976156) (lf 11342766215) (lf 11342766215)) (node (lf 647183) (lf 122054918258696) (lf 647183) (lf 647183)) (node (lf 132507057823949) (lf 9445804907121590779930) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 99516071190661) (lf 3309929) (lf 99516071190661) (lf 99516071190661)) (node (lf 61027123585039) (lf 1966280) (lf 61027123585039) (lf 61027123585039)) (node (lf 6107586587) (lf 8560081960708442816524) (lf 6107586587) (lf 6107586587)) (node (lf 8121131093) (lf 140750642741316) (lf 8121131093) (lf 8121131093))) (node (node (lf 8043618172539877081226) (lf 15033983072) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120639513) (lf 1135017067730141212) (lf 8120639513) (lf 8120639513)) (node (lf 1144036915530088606) (lf 8117360104038119899150) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304224653533) (lf 130857453863016) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 35736342749213) (lf 131954483085370) (lf 35736342749213) (lf 35736342749213)) (node (lf 565315) (lf 1080990369707769956) (lf 565315) (lf 565315)) (node (lf 131407143526599) (lf 7305793440084505690132) (lf 131407143526599) (lf 131407143526599)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p38090 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ce274bc46d08f63a5c798486791be219a74bc47108da11e423f858108b6116475190fb0d921e6c2bd86bd085a365c79381dd0b1e3a5a87dc47d1e6d43e623d8f309d4711c4236847d08fe160422c85790aee1e6c7a08da30b1e077475150f783ba15e246dc8bf11b6123c2278530a15700f485550f59ee6160c7bd50f380a211ac261841aa1e300ec0c780a4a1df0254049838f02a543b60eb81db06d943ae1398fa2a1d3163c24a490791be241a873c46f01694396029841ea1c7118c2bc505d824a139a447c3c7111d29be1ac839d009e092c068803294cf0e4415f4a4781f628661c28358942f02848694a1394ce284c50b87b31431284e3dd87c114dd207603e881d126a201a0faca1303ea417452350e186ca0d840fc5089a112263286fc5970a9522ce4598454a1bb225c45b50db807a436605390d7891e435640d8889117d434e1e2839c901724944055087a10e26f2866c30f05121af2845c4650af643342bb4943a116250a868c9371205433e1c98fe8a19b028404f83bf219704a40f750c98c7242ea863c3c10faa0fea862c3bf07e5430e0ae8398a1830d941b081eea17f25144a150bd8726406439e86390c5a1c541344a1383ea284a85dc3910e7542e627e81c702c542de11583f8a16b032c0b14897926e225a859c905082142c60b18fc5102142ae85580a4a15f18f481450ad893a13a2855c40f2153206c444889e904322944928820a14f237449a88b4912322444498940a14b25641018950a14703941a7487f928a21fa850c3c9061d0a063138280a13f0284824509d92de26343dd899485030a043035097877a425a84dc57f0b4142661c889ee923324641a7509784fa0cc418750958c6a1cea839c3910e1e18e439d4a4387961afa507ca4314ba1f1450750278e2e41ca7ebc38907820cec1fa4a099412409a531ca430f72298a464d08b1191293e14c835f1fae212a504ca09149d421e4da87bf138121ce1e390869007200c43950938ea61e9a848c93d1185423e1c0908d8e360d62845c945124d0a761be829ca11326443e0896e90a3245c428508781423eca83bc09d06720b9c014801720ed42163428786949f28643e28a4e925724b449550838e2e1e12840c801126128263dc87bb141141a60509068853b0a7483fc72f20fb214448b892ea0f70e041ac50798d0a0b9a83bc68104d141d60c28dd0a0e719f43c14a4b90da24a20fac1f514961f0450441f58f7e1f1450b41f183e20da40fa50719ba206346fc506f8e361e12836c803112141ae2d485e4a0d30eec1ce48cf919e23e648b88f8a0cf1c4482f83630e75419638a83870e752466830813a906324f44184805900a24643745063a0aa20ba830c86d1061417e2d4860690db24f4436488f8ebe1eaa43ac80510ea0d7a427c88f125a213a479c94511e53f8609d835f1fae20ba502cfe11f7527be387873a93bb27bc4ee82c3140920d63a986f69003200441a4a6b8ebe1bda533ca6714d61edc509505d8f86299a82dc8f3128a20ba82cc8f3128a212a82bc2d90ca219c282ac94511910c563a987a886270c4c1b38314a0a7069c11c505182360552827c12102a94136120828c90572444415504b8a1605e23c5c1d3039e0db23c3c78b0dd61e1a824c7590745411e0909045893a139a604c7112035301e38c878891170ea41f0835f1fae222a1fec2850b5e18120acc6eb0de613320a8c15906ca05421fcc3fd06c20fe25f0cbe1180e1edc6045043834e130c2a3504183520134057503f8e3a179281ec38f057d40ee0d29039813a01240575037871608840ab48ff87da0f9c1b64619913a18643ffc7ff11fd40d604e82e508ea012c0584905920a22664928898a0670e2415f903186ce0fd2817c473009206ac057502d871a1d027d7c04d1f5d10d62028434a0570274026846f016140a61c88740a04f29ac52387bd142540961c4838f046d1ab63568469094615bc3ae84d389ce0da43d544cb89961bbc26950238dd61bcc264502185be02c280fc1231f6d40761408608a0370e4439f501987261d0280bc3930e7d405604f80c2a0270a24808c5a90c09403e3888738a01b04a42ba83cd09ce1bcc3d5500b814e40261928813126e2192803c09f0182030c04a809302520f241c78fb690ab24d442a500587fe16ec01c8410a00716ec3375001902e3ffe48888d89ffb06e47fdc063090a02e27fcc49f0ded21763ff885c9fef196c2344ff588221ff63fe88989fe7143437b4857926e215a7f8c2f701753f067e088569fdf14442344fed80ba01fa7f5c65705e20b2a7f4c70f0e793f9e15d80949fcb0e2c1fd4fe389b63f8637488cb1fbf24f448d47fd8ffa205405348a1926a22827eec023003602527edc6510cdd3f661af886b1faf251443a4fd5877a0c627e9c2ad01293f4603180ba9f9f0ad404a4fcd807a029a7dcc3cd0ea63ee27e5c8111f9324d440e4fc7828a0db27e2c93510713f0e41d8fc1926e207a7dfc90711be20627dec5270e0a1dca472c8e711c93eee24b84da9f7315b43e687aa9f6f0a041b64fb5878e3ece3af83a09f63092412d80329f5f11bc20e4fad8716089c0a94fab8756081c1f04fa98d76300e144860a977b300c3088bbc9f4f0a04302462b850218ac21686069f4b048427342a785720a9c1b643db86de0f6a7d1c5a70be1094e12282530065) (ReplayFast.packedGroup 6 0x246a476c93d1275237e49e88ec910324f44404503928a140a066c945019921064a2884091bb237c4a647fb924a1fea452c925114921de49a88768fef24d43fb48d5926a242a458c93511b91ba649186e8915f248437448ad923a1ba2455c91f0dd1140e46a850288ab22bc22a48a9915a115243dc8ab08a921e6458845490ef22a422a435f90f60d7a412c87906bd1fe643b835e819b209406640138ff2004a3fdc7fb00251fde3fb8012a3bf028404f81f0a36f0ffc2dd8039236d475e0cd80af08b205e27e8c4851fa1439e023841ca1cb0274873505d894a417284ac3912129419e20190e48c3f187c8334fd78faa3f5a825c0a1209505ee050817a82ef02840bb417d814205f20bfc0a102fd10e62028438818f027c0634179814205e2254c407095102ce04e80b2816b027405a40ad813a02b220dc403083510de20284368867101421945b1881216c220cc403083110862018420883f100c20f441d88061072060c09f018102c604e80b0815f027405750f38806475a839c40321e530263ec90728c6b18d4604502f813a40ba7d7c4031f5d47762558546a3b70db40a48353020d476644b8808a3af014c23584c10bc610828d4c50923514756180904c817f027c0e8904b046a008406a83e507d602fc8e9c30106d9244e46f8912a3a3171c2eb86f6a39f11ac8e6c403089610728e5c78f0d4d43de282859721ed46ee0a391baa3930fac8e051c7809e099a8e2c809103e01f405c812f036e08c28e0c0692381470e1f2830706894706035836ca37746ec08451bf8c961a9a8ded11700fa293e1bd8a4ea377008404851b9a0b20a628dbc411120b2414337513d813a11cc0d4913ca36700f48d951b5806a46ca407c889101d46ce8d88490a08311ac04e9040a36322dc8d7c8130149026e15d80998132005404d51ad80ba445a7efc35f0dd23f7c43b51ab85660db2136c2e704cb09b400d82648187027c038830b018507860f0836ca353141c37b51a7836229f28d2c2bd06d921f61af889310f9468e2d2857a907724dc41d51a1805a04328cfc6470c8a16a4305519d888a19028b4c09f0a22079c8b4519ba33233a466e81871a1546668cc8185032639228ccce8d031a38ba8cbc295010146564048813926e204a88cc40708d13bfe20180530839286e1eb8f12942b3bdc3b68efe9417028488c49119416286c3dc8a1491b32364488889aa2d345a40bc51938eba1eaa8c8c36106212f2e1738bcaa31f16cc134518d80ce462e0218090a3131e7418686c0a2bb45740a743a1878a0e82899c09d2265461e57a8aed0f722bc2865c3c92195461637b914f081211a28c1c005059546060a98363062145fe14a832aa2fb00640168266a2f711e478048f7925a23da434c88910d145e611a823107160fd28bbc5b3229545d624e86f6a2e70ac40a58090a2e31cdc1b6491b92361ba28b7c049033e0344087516d8046099a8b5c02304c545a601080c0a2cf1fa45ad484591ce21128b2c03d0b763fd28b1c11d21dd4586298915b91ae22da481c903126e22da413c46b22b5020e49b88268103020c0008080a2bf04bc11b515d86d20fca859d0030b7642ca8adc40322b6151281bc11d206d456e26084bb22a120a6492882891c724ac4714839907224d444a48cd925a23328acc27d0621455e1c9836ca1bf141486f515580ce010404a5153917e21264448848a2a311a48a7c6630cc21bda062c09f01894536881836d0e6e1fd28a5c2e704cd230e23e847b1ec120c641888c2a29304bc084510d8b3244328a3c7a50af545163cd86c0a2870b9c5ad504388d6410a8a0c759073d44fe20486f6a27b0104057513b87160fca89cc855120144de0a5836ca16b113c85a5135828e024a899c04b015d44c603390149037222440d512f828e0422896c5910929211e488884691af24dc46b494991ee24b44a4512b8af615f428684e8a25322dc24a51278a0a15ea892c5050f3616542bd512388fe369a88dc09d22354486201846f009a176c20e511f81420344825511d813e446e03380c0a23303442888178a22b11cc04f81a9015d444601a80a6a20f1254195886711793efe2288fbea1f31b3c35f50f58c32104274bd11121ea441c2358e970b223dca74bd10708d643d423f8daf1d2e441c23590f5222a117403990f91d4d441e87a911508f611fc88c85911e62441c0398d98a20f117474c90f9220d44668888f388e6b1cd437b50f5a22a444423f858d0b1e14646dc8eb121ea01cc22e90f8a22b444423c91150b1a3d7288ac479222a3c9288bc03500fd445623584791ea942c60c290f1019642c241ec9111079444e2c78f70a2233bd423591110b1e3c22888ce9708fa3c4423f858108b21e6c2bd8e8b03ba3632887c58f1d3144363cd857aa217011c04b510980da10f421a51079b5e11ac6cc50ff88b61b342fc86bca1f307740604fbf9f7e029a74bce9721fe43e2882c0510211440e1f483ef06d93efe7df8670a1ff11ac23d90ff22033dac2c78ea8a1ff11ec2378d2b220243fc881807321fa3dd422e901501820ba4184830b1db23ddc87682db20163264023843d029a024a881c47b08fe36c2880c47908f63d5a87fc47b08fa3de2805c035052a402a87ec5f9087610d287dc7670ce13a8e3fa86b50fdd3a5e7518e9708da43ec3648afe9d4711c42368f2f0b1a)) (q (ReplayFast.packedGroup 6 0x4d1e1b5831081d74d1c07553498a96151c38c87550ded4d1e004807ca68b032c9875343878a05f2938c03f24e14d060f3911aa67f0b8c05852eb806e015c96b8809100e20ec7e492eaa2c7458c049533d887a41ca99dc06723a60a940a5918ca673192c33751a58552469299bc65120054cd627e9333890e21da992c067264a4caa0f2c0d1006609041b681e5060a031a8e9c0c123a64052998c51507860e7a997c30b061a0db2996c4bd256d4cae03391f8a65307ac993c1ed06d94c9606090150296050c8e9c3c923a54c8e02280671fa54c8625284e8a4af161492b531f83424c76068817ca63711a40be8761073d4c66069931789be12a298ac2650c761a52989c24f00651ba644386e8a62309041b6530f837613f40b15289831e4a2496b52df88da4b7a986c05308b21454289920f084147f624191fc83c307940f0530b82fa07948a0530989fe1404983c4b7115f231c457530585c20992981c4970b4e12dc2e088ef11894c0613991b921d54bfe24b84db096e424446552fda00e15fa97dc4bf241d4be60a591c0a5ef008c134487d826e21f446952f5880a3fda979c1c1042546d60d091b4a5e3011404952ef82860db2976c07706d94ba624492e8a5d706e485a80b8a5d3070405c52e7878a0e7a972c4710f0213142a652e38cb63fbe0508feea5c30f148a052df8bc2496a96ec5e123dd4b6e1c28156a5b3015c03e52b9a572029296bc13500f94b5602080ae816711d417280b2a5a711d417180b2a5a30294967c82b102d4b363bf8fe8a53f1c5494f52cb88da174c8735243808a490a964c489038e02f2963c0a101a2041c1238032a58b041c390810887431d641d052c383ba4472960c0c321da447295fc59b0a954af626a85e708714aee24185eb08494ae68548410a56f197c95ac65d0ded4ace13182670bbe0d62958c42905d2179c35f52af808e11b42f082e1055a108413282670e42008c0488147029a0d62956d1a90dee197c23452ab8cae21da954c65710f54a9e201846d08d14a9682f86bea5470a3c03f52a188da471a940c48925014a7e1c3873ca38f178477f4821a38e0d62088c42910423f42085c1110032042a8cad111232a445a94ec2d3014d4a6e0e880c68cf311b42e585dd082e46a42a6867908d14a6628986f6a52f478c18480c303b6075c87682a707d60d1294ac5a704e617c4384929391ea237c2e0529188e21a4488cc7810ef246a488c86f6a51f074490f528d85c20abc945c04f04ce00b408451e785c2479a944d1950149496e32d82e124b54a1e0ca84b321554a1641b88f0a5072054405807ca503071c05c527f902249f67e49262a44b011c912527b801610a293cc77b0ded49de23892758efe1a42492c819102221747e48924a4e711b421e85e121cd49c6259840ea3870b848e1526fa4c6207c40980a8a4db2044055526b80a6178421047af8fea1fcc3a987aea4d30f1c3af87aea4cf1704932c8ef1155498e1778fd0a4c3122c17e91e0a4bf0ba4192525d818201bc1b6525b8d961a52913c48b244d115641e8454a4b3196c3638694a3cf11c436a82af0baa1a6c1a382650f0241ea8e1c0450d960ab41a091c3068e0c0c92a91e6a4af13c42985255829a3f1a929c4e3025949464508894a49f2284214524d8daa175434a524b88da177434c87190841492638c8784a48f11b436a85d30d29491602582df0159490e15a8090a44b10f40368092a21b1b34886879b244949063cd8576a47f032c0c58162a47b1d8c1d0523b86da48e60918127006548de7e480b8a46b074c0be839f22821bcc37584cf0a9948ce0108092a463225427b8876a45f1db4338522da08e10ca8ecd1d90821217e42f82ca91674704048485f90be22ca915c2af068d48a6237804d015d489e02b8ff0a44b118c35e52238b3a08c22fac2430be9488648588f4a43f06648fb521d860a0e7a90dc2410065486625f86f6a42f0fc43688344a42b065401d80aaa42701442105211833246d2907c5cf0bc61bda906c5112219482e0e4887c882712cc2095209a0da1ba2903c79b0fe148160a282a4a407434443d85250ce1476e02791daa403244c35251ff808e01b421e8094a3fb17ac21451fb8d4a229e48988a6a3f301141568090a3ef03440bc51c987ca47228fac035014947ce3178346a3e31e3426a857ca317051c8c551ef88d601442618420a3db0c2480a51eb887641ca8f4c0570171479e8e48090a3cb05040a4836c8beb17242fa85b0a3c70c2406251e180ae02ea8dec073018d46d60688108a2cb141c28485cf0ded43d62fd828ca043029c00080baa00f1d7c1e3839e9feb0bdc7e8494d838e42e44a2c009017124f632582f70d4d24ee2cb9126926f17e421a493580e643f2152c2a5056e0db2496c0730181249605d800b0595248e23590e6924300d48de491f87fe43d248ec067200d246e01e8ff4922f11e48da48e788f21242461c3ff22c922b604e9020881f0ffc207441387fe104a206c3ff081910461ff841088571004215442588021092214c4010851109e200842687b70e9c1ed489388f2230a443c893110d214e4498852906f224c41b4889925a22b2412c92d1049217e444885e905b222441648239112208a43dc93710f5004e49b801291a3239c46848c791ce231a41fc8e7107d23be48b88ee90c3245c430490b927a) (q (ReplayFast.packedGroup 6 0x9c4490543d800202e2167c651059d193601d81950149071602e8426838700e41ff84f7116e22d445c889710f63f24405840f0c9a193c05c807d00fe12c4256890b038607141bd82710ff150ee86e840ea87300f405248ab90a222aa99fc475267d50de1398611053550d613182670c5a4192a19c7ad0f4e0d84375873ca86318f480d469b8dfa1ca2349c69308b61a6aa17c2890c0923a641b88e8a85b14440bd484f80660a0c1b643e1909e0f823aac7550eae11a2a15c39302ad1e4e33f862f082a17921dbc3b70f2550a600a802304d5509e18681db0189509617882cc926f10fc0368936a847100c2358468a84311cc0d48546a83f1fcc3f8870f2035246e1ff891aa83b1c04397541b8e9e0e62a0cc0732029505e3a28792a82b1f2c1e586b50629420637f813b21021cb2a09c7b7075a0f72269c6eb0dde15a426954118d621eb2a07c71b148d503608a940b81ca04eaa04c47b091a429c2af51b7a00a46dc44c845111721242a03c47f09224ec405d54058cb61a5aa01c7530f554c0640a881311324c0420854018a0a11a28e7c053239d4ffe00080a4a7fb1b2c35f53fb88fa12429b2c40126c94fe69d88fd0a7ef01749fad1fd27e74e6c47353f185be02d29f7c19323624e9a9f6c58d09194fae28e866ca7d322844059362a7cf151c2a784ef0ece23de43b89010ce122b602588ac8dcf23dc46685f10dce136a871d0e30aee0f343d453e5847a09e416553c3a786099a980c05d1012228c03e807f08520dec98053e3901645229b1c05d09e24d8a9a1d34323ed4f6e14c93db0b814f8602e939f00720ffc40488a3116e01f4213848f0266162410580a52156205497f88990e1210429efc51b081d4a5e3679296a50b4a142e053dd88c61a529edc8df10994f662318546817f02fc63d53d38b2a490205fc0bf08894f3602481ab01694b5e01b92d68baf131c90c40bf8896175c05f8f0127a64f329ebc51127ab067c8fb53d1809a176c15793d108414f4e8178479009a3c242c793a7116e235c2ed8421095648a40c0819f0a6213dc72353d185be099408280b4a79f0e7c0bf53cda79a00dc6fb53cd80ba37dc96b880b279722e447345d78bae1112944d3c921aa4e9a2ebc0bf08964a2478084790bae3c249d388b7102634249e4c0350ce7064c05245d788f247bc26185b30bae174c2e38d091e1e46a401a865105b2029c40c8813120e22dc339848f0ece16042a252899e02017494453b9a74a123a944d3b91a124a246fb52d383524b4a9a8c79b0b4a438a05fc0bf26a211129e3d237100d4d4602688ad1d8902fe05f8c7a9067215c409865105b221ec05384ef000a4d440be415f90ae204c32882d910f602a4053815f000a0b3a05fcf01017e20cc6844e89833207548fb48339d12112c4198444a51b1754946483390663a2a9e1c23b00254ad634d86950eaa4ad29dfc5db23dd20ce01a860d1d8a20cc723819911ce22dc9df88131b1a029c0e882d305b247dc7878463248d20ce01a805d01b618349e18811102a22844058427085246b403e811704e60dec09d8833278b214414c53c3814a029c0c682d91e123c3c2e991ee817f02fc63d53c1a11e09929dec2af05c20d1a9ddc5d324b102fe05f8f00a76f077406040bf88963b1474480bea2bf1dfc2cd854b08c61a4205fd3bd27763a2c684805d277202fc8af51e787e2075411a40bf9bee065478491e7014e204c45b848f0b02471405f51e785b2479a8afc05d27724edc052848f102616048e2915f017f02fc6c653bf80ba22d445c8fc91142202c8f080b9084e0be417d811912414eee68493bb1c8e06246fb52618cbe197426084bb0ded3f2e7e59260a2bf16046848f09014a160c2c688151e163c4c40581d507e2457c03e53bd83024eea8f3d1e71e1d4eee47393b7a7724edc45b53b9806a00dc66553b79026029468453b587e20d1a9d9c58f037211fc9d5848ea763208c45f53af91ce4eb643b88b4a75722d47e491e8a75306e405c53a78b1e123a9b2d1fd0c964d929d2c80f117d4e8e328805d08f2239c45b88b511724344450880b0cde3fb67f68428a74301749cfc03525114e763bf8544a60b178498251cf8bc2473a744c47f1d114e6e45288b8a54b196c365830901864a9434a4535a2b614d29ccc651272f19bc9cac90311cd4e4e01a939191ce3c1686a80a69d8713dc43d4e8988f211ec23e8e891e0e3b0c6c58f05271f07748f1538da3c60c2487683eb05560cf29c5c03b014d3fb63088feca7130b6468653879f92218a9c2c00b26a94e0e2029150a7030e140a950b387fe42ca9bfc021012d4df628881f6a6f7097c08553798cb61b02505c1e714154dde15882a104a64dd6067836c90f3480443c537388963eba9b8c39f0ec211a29b7c7670d314cde16b9336a6db0a3c1a052a989064aa29b5d1d326d307ac0605315820a4adc98a53678b521bda9b2c8a51151452601c840f229201f29b1c4f509e600e4213807d022e4d8a8a4c4ab22914d8e2078411084e10a425885a71fc54d86328887aa5971104965535f889641ca9aed11b079244c29adc1ed22354d662b084d508654d5e17b80bca6ab194416b82caa6a719441655351872e0b3a970c17d25c205e248ec06d086a24742194ff189163fc29a7c473034602ba92bc4b324e2236492b534d86e61caa9a5c2fd1fa1) (ReplayFast.packedGroup 6 0x3872ab8c18124de119422e80a1002e009c084854d0e36423cab89573aae606140c48ddeaae737540c78e32aae3060422e84650a9a151c01380170212028404f822f0b2e166c7dc90e10e7a55c40c4909d1cdd55c684e8e1ca4df49bc04e8d08a4df49bc07d956912aa55cc0c68e8b1e12119493780fb020611742a3809f0446165cab88958aaf725ac0ae8958aaf300d4941c0572506029aab9c09d1a1255cc05081851c8d55de85f884aaaeb1f3c2bd5573a4de03ec4aa55719b1a071c785556f87860e72ab6c2d51af92706050809d138106eeab68d6f037636c2ab6c1c703723aa24e0c1ad045227040d9526f813a49bc684556b8b1a34ca937d26f2ad30284723526f869204bc9378df6a5a3003405d526f8076032c0c492d101d128d616a926e938303ec232845d070a0d64a0787210a8926c64d885290a5628d24d8c9b10a4e2702ab3c405080e52daab2c97f12f600caab1c12b085e42b28aec38b044e45728ebc1d123ae513e01080c0a2c70f240498095289e458c0a5827d06d9558614483168f3f1e7c0ef857aaabf0da427348e191c21582aaec38f06d9556e8579019012155669318ed0aaaf064c05453f9a7f2239aaaac32506ea0c9aaa9c1a3016955468788e08aa9f024c31d8090aa9b17f4826405b80b2016aaa5d51f2a933f24a425387aa3e4e1c19255478dee453c2049400aa8b0bbc192554388c21b12a12c657284954ae02e952b11cd5506192886510ce215c45e82cb08a21242a8cc073117a546448984530d4554fe0368094aa7b135421c553b80c647f28add15b0a6554e62308032a75b4eb424653c7a78e01f2a9bc0d1243e144c8259535a58a1324084538d81864e328b6c01522d954ce01183fd086947ee24191fb29e154c60368434aa5f16a430148e191c2208c05c552d88fe015c248952ba74a01faa94c2f7201202a2a93c47303464b52a92c0d5039e05e2a91c2a10482098aa90c0cf02860432a8fc2ef017554761568346a9b3195ca6c461b8bbe173437b46178e4a419430d8617051e16cc132551ba1ae1932a8cc8bd116a244c45885630abe06dc26a80c708720ba42f386a8aa2f087c49655158b0611ec2494e9789223a5c24a551385fa2072a88c47d08f63d229f0c47927c14f7622c93dcaa1f011c20f550d88fa49c486e93ecaa1709cca84c5a70be543e618490f8aa0f01cc2ff84349fdb00e445b88b51172225c450880b1fda1042a82c47d092551262429448aa070b5405355018c9619549335471a8e251f2a7fc5d508ea0b9492c52b180c63f2445092b1017553f627b818702c553ee16b8651092653e6481866ea9ef00e4207545d807a103a327c5a70b76193c9108fa2a6b313c44588fc90b0a4ba40e0805526b151264508fc900c6512405c84d528b953d69f28fa2a9e711c423186770a9953c602e8428a9df0b54177900a8bbb0b6c05345cb8b9617748d48544a3bb06048ee54ed85b63efaa75c12909cd53a62ea8692a9cf10cc09090eea9cb144426f80d70951502e0ee892ca73b14142ca939c9dff10ec77f435d86e2502a09fc1191f7504e609f835d02711e463a28790a9c70dcc39654e1806a5342976c07525d9537e237841aa9bb00ec05294dba1aa239aa6cc78f0d45535e8a3860aa9ab015c23f8811102a3f2440580bb017201fca468115076a09c41bd8fe0a9a7013421054d180ae11fc9dcd3b900f9016e02d8874a99f11e40e254cd8906109aa65c02d003604328d0c04f234209aaa64d07f0531531e24b84b6a98b0e7c0be54c39176123a94ec8132539530686b80a4a97f10142344fdf8b4e3f7aa5ec185287152ee0398432a9730e2c1fb54b7824213a2a5ac36906c2055aa59c01525ed52c630a8611165152be5258350a95b11ac21052e782fa4b9c0bc54ab809e0434a54c02d04d1529e2358047084152962429448a94711fc24754a18dfe1cb2a4fc56d079a1eb2a4ec43509d1526e1bf81151049040608080f300655266047863b0895525e0298420a92b0b84a02549385b23c7a0fcc11d03f1476601c91d92919524608f811b0065523e86e848ea91b00e403e548b88fe02ea40ec47f00ae207405d548983021522a43c2510e45521645a8490a90700fca3e494d9f8a3f24244894ca903204ca3fc8b7092151f62dd8410a8f71b24a0252b9807a4ae2a3cc125006551de0918032a82f1d14a0b877311da251a445c32104e2222aa3ac47f017951ce23f8490a8e34374248546f807e103aa36c491007e50eaa35c46308b21b24348534d8e024d32401c80312812e6e3098b9aa8d321fc49c47fd807a1ff4207546780ae01fa85cc04f020d2f3e5e78b7b02ba2eb27e1cfc321715196310905e97cf013c9ba8108976f2edc5f3861517d9518e325847d10ed48de02b92371021518649280a8a8bf0b6c338545d836e15e2800c1950c9a4004298545ba74e516645b889724e1515e0368432a8ab13c423d887aa8a720544098899116e103c24784ab0b0215222a7c063085115262a484590a9d51461e48310a5d7060c975543d90263f24a1e80a4a89f049c08e80928ce700f4339544d80824cfaa25c19d209551260318426a88f14440ea8578a88b011c21e891ca47f13dc91f48d9881e2364298544383a20302a20c1d1223950fe23a9038a46b48d40bc4921806a015c8f080b9222e01f41da8115063a)))) (q (q (ReplayFast.packedGroup 6 0x3edaa3bc2b7057650641828301125a1014ad48067123a580421c83fd28ed58fe03380432c7b110c04a52ad88e24ab2b1dc4710d22118c2a2563989060712b1bc4792c6b01747f6530b81a24c2c8fb563388f658c627e887686670994a14833320294cce2788657266558be09a92d7001203a2b16c6d529d158ae02e91fcac53019c9b5562788fa386ab12c123023a42e2b11c5890b223e3ab10c1e70181587e0ce81d1289e412ab0ec2b101214a6628a9298ac37019c89a561988fa4e9a86ec40f21ba1252b0bc4592c2b118c34c5613a1aa540ab08c8b72a29583e0e9921b23b558362268434ac1707740625609803a00c4131560781a205fab02c073125a580eb008438a4bb43b492e52538612196c92991ed0d820d041a180c5024e0f341c48fb6ac0304a41b655ff91aa22d28e5c487239551de033809f054a0234a3b55fd82864632afdc78f165d57be01e95ef11cd57e62219322abef167411a55f5a1ba5452af9c11d02a5158e228856289c304942705537833254da963c04f258d565e3819596a04311fc81043dd8f820f72a6cc48729b1569e23c93a6a2bf11c48af508186fe4202a06c37128194fb623e93eca19f0b84867534d86e64d32a4ad00f29291e7e2cc879ea7fb0b5c8db53bd8daa4ef29e8c46f27a1494e18493fc80eb01d4929524d85c24932943c3ff250d104e01f8412aaf70efcad3552180865482380c3730e01548e0229522aa170eb4abd454f890a153a852c3b32149537e308950aa83b0dcca0e542b824250aaa0dc3b3283548360ea920ca1d718448754905920a10429e6c4732799534e02694dea15b11bca695095824242b22fac6610be92cd6388909495eb2ccc57a87c1166957c6af784909f9f01147e7482190420992af7d0dd0821433e23882bb0daa01142ea826524b6099c12082430d261dfcaf78023219d57be21f860b253e18fa867d0cf012d57b616985b30d31433e8678646aa6b104486e93faa14f1484336456189e2158234fc51309cd158e27885830d3e5454853856289c304842709534abd7010c04955e98086051c9084a4394861af2ac0c0452b01188e2d486231f4d579e2ed9066a3bb51748ee9438a1570ffc85555e588de22b2872c04d21c9447e0d0911eabc710f487352cfa59e03a2af0c05d2919577e23c94f0a4af064492b5205abbe024c9028094abbf01ac0349255054a0262aeec4f1200144d60219134abb7051c8fc4fd3808a3f4aaecd11d28a244c2aebd0a9242957563058640aba70e4c39e55d1a74e4354aab4fe7808e11047f3536f808646ea85ad2b726dd060e0c190b4a70b22d47e488b710ae0bbc9c2951ea38b015c8e255cf81e200caad8c47b2b61573694f8646ab970f1498d55c989e214caae3c1a12291571627c8773900a24e43b955c385b6230aae0c469227f101c89f534583064d12416c2e50d3103ae2c78039096604d40c888db101e20b407555bf833e282aadec7130e71454620184bb0a6e45429b6c2e926d956ee2f58afc89031004278848110ed487628a80c5243a5692adcc6bf0d860f3433195b78ada1eaaa61c43b017d471e05f91c6a39b01448e64e898a223a227ffc53108f63ffca61526b88da49aa9d5c047087a106a91ec47f27564e9a0bac175247956d642b9354ab6749c409d55b18b12123a470c1c10912161427888e0ab5f11fc9d355ad893a1392ad5c4f1266556a603391ecab4f0884a5c534d8e02292c9a655a581a205da90dc40500ee486aad1c12102a51ae635c8468ab4338bc0e38e8eab3f1d2c3b9559d814202748cd559b8aaa04faaccc721020628624e0c0fb1381565e3358770a117119484582210af5565637e86152b270df4395559186fe52824a8c3b312a14336233809f219a0c4aac7c87f10d5563649f892b0e592246383834e87bb0de437d874b07ba22443b8558b8c7240a2380c701069956263ed838d1fd1561e07d8152ab0b03ec0d6558390fe0e62a71c70129c556061568266aadf0284ab7557f8e960e62abec3cb0f5955ee3db95718e8a1e52ab4c3c30d8152560148017253e40a413452b1902622dca39523788fe48dc8fa522b8db248aa4dbc613136d49be9d892c882c302740b08d08a14b1d3c3ca4a638382399a52eca6314b9427e36594949f970b547624a17a1aa02a24b0c5b3257125463a785570f291cfe38a873e929f0efc1fb43e186ea0f8414c488b870e0d6239fc3870e7d21ce24292b0858f119c22e82e10d2d058604f8d8d2ae255a49378017003e3f2c4b082510122257463d803500ae02ac4088fc910e625ac4458fc9129e0b1c3fb816108fe02e2445c47f23c121ce4a8837b014221cc834909f142e0e741e1899512de2644852895912ca1edc08a888a9f970b5476282d924de55c4787801f23f2261c63d86cb1e223f2c8fa55738e42041483d55718142391cab8818d1e1155c605095711c8e06147455571aae21c840c0926f0142027cab98239045e14f42cb859b21c21cf4844d0891e2555ceab89573097a0604233846508ba41a4abd854b2afa0b4c4b582d905aa0b0c7878ec512ca1de430d83350d2955f6937838108ca11742a58231077e02744b0957d07ea1dfc173557d8672261aabdd069044a55ecab45573aae21c84937907b014255cc0c0809f047208bc29e85970b36438439e957d03124224737557da112) (q (ReplayFast.packedGroup 6 0x27c8c096852d054606898936926b646028b1d11b26b65a0a83ec0932486110a06ac0d500651886ad8849108f23d5a14dd07d0536047488d429b88165a9c83e862122f64d7424888bf109222dc44b8041056a4554097806700f6027c88d91312d5e06dcb5b829b22c6054c8b99685ad6a0a0c134516385d218341b183110d3a5a5a83ec40b2d4e019c921462188165a9c8bd807b22c6019c020935b26d25acc0478491116e225c88d81b7025e22fc42496b7053644c442b968f2d090a6e30685b30c4218cc317840d15762c9c595827306fa1bfc395907d05355ade1eb8591042d5a160208067013e5a14b5a826904820c42b5ac14b008203ec07892d508ae213ab42c2e900825a12b47d131092222dc42b90d122c6019c020935b26d25acc047911b2d1e030c17480411cd25a160a983852d0a09a2b4bc491117a219c45a88a1116e215c868807b2d2e3c02b59d1a501215ac601f9470ad5f4d740f9911aad5b24bc47785c09ecf11f423c8f66ad5717acb3656a988165a9e2219162ad4b010c0a180cf021128160328a04ad470ac4150836c884b109469742eb85d60bb43fc4425884a33eab44c6512c6110962128cea9cd35a0c8b98e68aa17244c433885721a219449aa969710f6002ca8596890d4d5a5e32882d72aee4d541929555001608f414d8429109623cca7a568f8b6655da67ac3532171109667a968f00f611e424888b705ae22d445088bd0c1a1092455c86708fa542c2c488aa99eb5a5c67a56a188f2239ca38924f916a0004927569f914247f2b4ec143019e04b2b4bcd2d2d1e5a64473568f8246347a212c913112e215c41d90d107fe1944abb887b0ce21094178950b1fd61a9c00596898ab2109a212c74905ae16dc2df8425081e000421384291197126c91094f4884b1d2416b85210932242c444880511ea232c44188c129ea12dc2148425001601949aa82cf09b60bb49a283988c3316ec32882d70c32001448255fd917a520e489966ca273453c36247ef8c962412091c7ef1d8a048c7874e69abfa07ca091d13105d2458c21f911b26ba0114033809f024639a4b4796830dba0d8c15082410512486c459843901de03c41f982690b6644e4a41889d120e55daa41c411000a18647555139ad122a4c1068aee9cd34d0489882e9223606dc8b1843f290644e444e88951132241c7e288b909224cdc70b81831cd144e6786947d000a186699b913926a9048e898911b22c610fc9ae8045013e5a5c817859f2d3a5a7c09180d1243645ca091d35d223610148b1843f008a019c04f81f30252048cafe843900660a3c12385e72a4212ac74885bb0c321032b4fd69b162d5a7603386dd0d66030c21c9173025207cab4dc58922015a5eb4b9483a906227448393371d555a664819336a9073aaca418ddead2f5a5c44e8899120e22e4ad893371ee95a5eb4b8e151c2e11ec2c485bb29f55a5e01f9695a8fa3c32b49c4ab08191fbe3f78cfaad1f5a3449680c32d051fbe3f78d2ead1315ac58b5683808a019c0f5968ea2e70114033917303c159b632b966c8fdf1fbc44e88bd2d0624dcb4456839a5a51f40029682ad134fec6985683a66e240442a968326a95a1e248847b1a551fbe0228067120e2174b449687087e0ad404b96930866048421a85fd080a027c32882d72aee19c42d987670fde054c1b681ed237a0ba49aa823b006603c413447ef86c20e4c1c583110c8e46f436f856b0aea1fbab49c0672d0e10fc022968910ba027c202843320ba00cc11d82d71fd634c2b3ac045056259d2b48c02d04c55a3e8b9836cad1b07b4b45c30d23795a2649b9687920e4cdc696544f83ce513c0bf568584764d52abbc2d71fb5542e325891310ce241c16b82f1267219c435386a5064a0c9caaa950b2aee50dab3fc4f72cfd5a0e1749418ad030bc435348f78c9623dab3fc1870a6159f6068804b013e115c22c803327aa09040f0567b823a0354825555388e6554ab3cc30d03da031aa6fc4f7274e46aea3188b4a0b30a8c8d548ab85ae0bc445594fb064a5554a6f9059286d59de285854c8bf717ec826567586a6098a22ac4fd08aa4d12b39c1a32ce3142c0bd56078a22581a455c2f105ae192c1ff848710f21a9427c84fb121a2454868885710d219bc7f59555064a16fc2db823d11560a6ab37d34908d151464969451283159b617886a4a2c7019c020911b22c644c2b35c19f2b4953e6a7c95b091ab2354480531f8a164c7ab34c305018a0efc1a1531384c24c4ab33c265211e0d1ab32c2ab06a60992951c055254645b2b31c09f080a01cc496941908d2404c2b88438a0eb063c83a5661836a581c0d8536980de4da2b2fc1e7018e00840bf565d880a111c4ba565b88b2118c34b565980e2474ab2bc1d102f55956727818d1e350ae617086d5057153ce238869329e61a62b29ce8d032a376a854c49d099102ae05590a9081d594618281db018d593e27b84f118ad20e69388839247d593623e847b1f19592e21f9649a4aa026264ac47d08f2325215cd64906020c1492e83eb05720d1ab24d015018a0d0403781db054d46360a3918c992711e423d8c92a4a71b2c92955d7abae49c2b23c03d1e0b3c1424856458b06163475e56439bbe49c475356419d6a06546f05477811a506415bc3052bfa4cea046d419060a24b403382b728ee023421a84330252) (ReplayFast.packedGroup 6 0x4bc14794aa8247215c32882d726c253d427d922080b310941a9826c801f048c02c800ea527160c2469455116d08469998dea816b11cc0d1850b016a08442a65209807251c2901c8b721d146e69b088b6a31f13c49b05149a1d609cc09b91b8a1f70ba43614cf38eee1df4aa3405980b23b12602c58f1dad251e21984390bf21132463c6010871216e02e8479007222dc45a88b92c6e225c450880b29ee1044a78929500fd1e462598ea68e673ad49388de080b3016474542cd9f76233c875421185a643ea02ccc7b1e1e016410882cc895f067c068805d22910b3616693fb21d23dc2166c0390ca20b5c48285b70b7e22dc45e88b910ce244c4058f1108fa0b32108c059042211469fd8f10842301647878c7b007222dc44b84110b6e53dc38484ab117e212445c880b117a244c433885721a233d43b384510422434467a8767112e53dc25583ff095e463c42d847d08f614147bc44af9c36589c1664451807222dc44b84110b6e53dc38488b9101622f448988670a3245ec16688c71eb5084609a92d70102002c9aa82e9064208448de40599e1e31ec01c873300b2239cad88491092a43a47b584510b223d54b468f7300e60b5c9fe879b120a3db42d985f90d9a10e436184e306164164901836c80b300e445b8897082216dca7b8709200a215c86887330d3a0ffc32882d719ea016478484ad28aa48bc3b58f0b1e263c34485879b0d9a17e44a388f50f2253d46024059916e434467a86510072225c20885b729ee1c241ff917b00b221ec290874909324c1a02cc8b721a233d416b8039112e10442db94f70e1222e44058857026a4b5c2578081001601641499355059e0bac3a5890a8e6711cc67995b109221254228873322f5480e39b863e8e6710142c885810072027c7858f130a0a5a34a00912524820b5c9fe86630cc207ac26f89051e1a1bdc82c85b30bf21b343994cf387fe22dc45c88bf21a2215c44b880b109253dc2558cf3240637dc785847b231d480e45b90d124061d9c67a52038a0a216c6fb4cf3826a4b5c040800b00aa33ca8c7d0d10ca233d443d876709de216a463c47900ba231a42ac05d10a933d632882d70ce133ce32882d726aa19c417483210ece031c108c1b7042e08442c094888e671ccc31f4c17852217c2608c49b244122ae455857a91f3125c457c8af298d232e325867091571e34432c2e90d4d218e3d0876490b711cc0d5854c8fef00b413540df81be1fda42cc19f263917c62d392930be1215623c8039116e22d445c88971142202ca7b841129e2071403f870904e6125c327400f801e33ea3fcc8f9125d003e00787f919e6048c6088d2f07fe11f49fd88b5116e434442b88bd10ce244c44b94f70072104438485b7101b192c16b82f1284a21dc33883272aaa1a9c3a584992412504a3fcc00f1a5e203401c8d3108fa4fec45b88bd1172225c4338913101653dc20887090b6e0b36325889729ee215c86883ff05ae0bc49aa82cd2cda21ec3389555064e4f94005874b074e1264a46890b02661fe2406c00f1a5e048c611880d05d24fec45a88a1117a22dc23e861919ea22aa406cc2327f622d445088bd116e11f4a0c8cf5182d003e0078cea842b242c47a90ea801f048c697821505d2306401c918f125a06dc4658491092a43a422784510b220b5c42a968f009e16fc007880c90ab12542c8849108a2113c87481b705ae5a3c2df800f10b2002c004935510b6215441e8863064e08340b18ce103ce5a1a42cc2d72d1e16cc01c948d00fe083c14783272296219411d95b4901b0b5c900800b26aa550442c8855052620a4431832707a60834667805bac5e0d3402d886a801f0b5c404880d21a220ec42b88670ce24d5416683272b3e003c3a583d3041a24e40b19582a4034b5c667518f9196239c68f48cb916e22e442b880b26aa002c96b88cb009e332a465c039116e225c20885b31172202c42b9355001608ec9004215824634bca0c9015018a01540db869d0816232c8c7869d042a347a900c07f051e452a10ac2d70ca200e41ff88e708f254ac46388b7117e0c842c7920310920852465c3ff182e11e4248865105ae22dc45a887721a2215c45093372aee19c421384290b7e16dc3a488caa3234e6cad848c78072239ca9588b7116a22e47f68291112e2284405840f082253c40e292d70e123e8ca6388c711f5463e2228acc99eb43441ff82f1266e542a48fc14b19e91ade1208268884b4cbc06385fb264d0a6e2f585bb0c961044482891f113a0c74900412382461094787829b0d6e3a028c0c4f728c545ce0db8838a2c746ac24646b785360104033840b20fa1adc8989163232245cc0a980672d5e067cb3e92d4a2e70da49a3516385d2019c04f935b26d246048ac96b50622548c16996972d051ade2058067008241f4898911b05d20474b5482b50d6e45ccb5781532a4e0e1416b918e8d6f5aa488d840b00ce010483e811d01861adc8b181528d6f0ad4898840b00ce010483e809f02960e141c982e90d6e02c413184730476590c9aa46b785d20b4c8c784730a0a1adcb4bc5b32d1f1944abb89051202001442a93548d6f09a401884690d6e1abc31f518f8ca2590c9aa80050476463c482564390b22264b215173a236030c8b996aead0b1e6c2ca87f2a3230d8c8c8429b85363b12b41d13122364da49ad804100ce))) (q (ReplayFast.packedGroup 6 0x15ea2b0c53107fe158470a847b2c6d385606194270d3a01ec20582cd1c2a069478a8f5724ba01cc4a3836520ba476a78ac1a5276e4da401091da9c2b44548eb840b09963c54a05892d1cce45cc70a4f158816111470784b315ed158688a91d70a62158423d8491116e11ec1ff95831cc915862b091151e29158634e91150aa2502c1668f548a633b7402581fb27fa11ec298953d0b0654547b388b500e622c42b04531a7fa11ec2a891d700f607ec2059427018654f42c19515116e4a1473588d7112e3d6429894f700e6251c70c84ab288554f688a8f6ea88741740d29546a7fb44540fd93fd1ede3d9ca058f769ecf3d9c7ac8f83250a4fea9fecf7728161a7442f8f58901b00e423d8491116e225c20885b729ee1c2445a88bd1226219c0fd83ff23ae44548c7885721a22034ac18e76a10304548404ca9802a510a2b0c92d283251440db82892a7a1582650c65112090b3602e803908f2239c45b88b51172225c450880b29ee0b342084c95818200840838381045d14c627b84b3031614c247bc3530215217e42d88e68c33003c09186191952217c637804b1952186442f83ff23ae44549fe8c9511ee545445a8c552302327264ad1d7192a32829fed1151952186464b885fa586010489e91d710be315e76b8ed907fe545445a8e3b23023b7a42fc04123ae217c96196431ef2399c23e82f109ee315a42fc04123ae44f49fe83ff25865934033840b1ee2399432584fd05ae0bc4b19936110be22d4451890d001641f4a55848d237e0514a858553084e3d529fed13d25863daa654c619193644f49618f6f1eee160c23d848d07fe22d49998f828c3318649fe8c6e90735a8c0484619aa82012c9fe83ff222a1864039917b107258dc64b4839a3ae20e464c8ca1ac160ba462b84f718a9315e16b865107fe4d8443b885f116e240444a8005091a32a467a4839a22a325a30cd11523ae0ffc9db861908f6325cb27962e8c33405417480c103ae06dc9db911523ae030ca138c571942186416b883924ba4164b478c490b6606948ed83532951590e23d83ff2c6f13c4b17d1b92a29589e8dc848cab674954b59554199364ff606194270816495483e4c9588fa11ec64a940b195923de47b847d195923de1ff8cad18ae328432582f109ee460416b885f112a22d447b8005091a32a6293840e8c331864654521184a2042a455c435125a17f40ed81d705374694b24412399f6048c23e8d310536048c23c800f08f634bc4558d1f1a5634a40ee93fd1a5a58dc2fc8907221a22f469988d38b1a1252455c12308fa34c4007829b024611e423d8d2f1a3e01ec2058073128e34ac0ee968d0b2e141426f84e3237a15ec174830b0d6a1aec3d0843505ae5a3c22685b32c4d048e14d8039001e07ec6978491116e22f445a90d110ae225c433891329ee104438485b7024658ba42ac8d3106e56ca091c123053634bc24888b500f6003c205869d1156215403989470aa2102c1ff948f2a82013c0cc928f09c21a7a42ac551092222dc44b94f7095622e440588b507fe347ca4788552bc2013cb18812f24223382455c69d02460a6c01c8d2f092222dc8689471001e22acb1bcd2b1a5a34a40ee85f9221a34cc3b68cf4915700e445b8897082253dc45c880b116a2284ada8d1e8247003c14d8d2f1156048c01c8491116e225c20885b729ee1c2445a88bd1226219c42b90d103f658be1ff880d1a61048e01c8491116e225c20894f70e1222e440588b511420ffc34e812300420154b1b8bf100fe0714214829119c2125c32796308247154424888b500f6102c1ff81231a3e251c82e8bf12a81551e8f28108aa835a2467041238d3a00e424888b7112e10442db94f70e1222d4450947107fe01740e28429092e048a455cd2f053600e424888b7112e10442db94f70e1222f4489886710ae434445a800f03f60ffcaa096372c5e22acaa381dd0b2e14148de857b05d21e348df8d309157348c69281dd0b2e141432588ab018d58de0398d1eac5f003c14d84912a8200e445b8897082216cc68f8d2b081601ec4a3800f03ba165c282968d09be138c8de857b06161e8435a86bb086a589c226473586da416439a562786da41642fa87358e6a18faaa0c8b511420714aa08d2aa0b743ac82d95b2ab6b01741665285807222dc44b841129ee1c2445c880b116a228402e9637038a10a4af0807f022e169c14992852b650b3601c82cd00fd560e27e9360aa8f203469f42cd838a10a4af0811705990a6e14d8c18aa83135487b43158f9e0c525f8c1d128950a6e5f8800f2586019c2058045295641f40a3829b056a025421f92c11126523e6678d2b1a524476a47927097e3102c0078bf1028e41f25f8c00f081641f488e8067295643b4111821b17ca0b9ca914be5ab320d645d6c71b0a910a6e007840b20fa051403394ab008a34bc96192c10dba542c2758443053602545f282a12d4643b40638bad079615745f8550b813e1014a0c892d03b643b4427828929e3417421c507d80ce52ac022907d012224b415090eca95701140a6961ca91f160ca475489877a0fd214dd2c31a4611e49618cd31a4634f401f92c1053634faa12c49d1f4a041aa09c2e926a54f961ff88a126c621da9a3c1e70af14c9e325848310f54c76468813ea60f12c42568fe2a52b1fa41fc442587821eb2136c07d00fe) (q (ReplayFast.packedGroup 6 0x32d601e83ff196a1944053910d10223da4a05892d1f3e0744b198e7eabf30fc436c8344a33f192c8594ca18e6e11148cf4c93994249b42058c932bf249b47dfc92d03ae3982649d26d19420b647df91f1007a327418494192c16324c7824fbf807a102c03d96472cfa11347df80a715820ce44098aeb116e1f0c24a5687a64641f683e8443028a3982b41c2d90ac159f603d943aa9930df4a6455cd8246244c45e93fa994349b494b82d9007a3284ae6926d081641f49369671a262019cb28830124a947c616c91f0ab9b49b416c85b308161ec4ae6803d0ac241647bc55cd855e4edca05960b002a008c8b68445065e5734134565f8d9e0d0264fc5870919226e3b688ca90573e0464f89371eb903b644d882b01d9593e38f8a18886f01b421b5649804210ca918d23124e12486169803d28e622dc45a88b9112e3f244058411124216ccac08c80a78f015c9e3562f89e214ba8d5d1ab27f5583e016801b021d5726404881f124102f623f9473276202f204dc1470135560e2859525034e013c050850b243e0344b0755558bfa18faaa3c06d1fa554fe16c91b6aa1701b422154ed8472047411a547da4360db29f5c64b2a0a4faca31543b889a2bfaa15c48b05fa249649280a6a82f4a640bf47a1814e2064408885d1f921e82910c74d2441504ea1d84908f431e8405d53358ac23272936c2d924bf46dc6c651dd887e54fa8dbc03d22ef11fc7825053828e414a8a5c5d90e360992886c03d22ed3aa601e80a7102622dc9fd8db697e3204c44b91dc8c330b640534531830208d2185c287109d02ae01e85450a9612ac0c080aa80b30624052400f80b23b7400782d9001e01642988de70c3200f4aeb8ed717e231bc8db891b014e1ff42b08edb10222054450880b221a3b7c2a890f706163b5423c95b497e3016400785311bce575c76b8619007a028c1ff92c3059a3b6476f864b0fde42cc75485b31db638ec15a8bf105ce45f230cc03d1d0243c440a889928fa3b6c40c885d229631bc9cf800b00aa18628a5c5611dbe24dc9c88ed4a21b3b6482cc47b2c8d14c602c800f007a029c40a889928fa3b6c40c885d0ac23b7c82c8ed500e624dc63790150a62504a82cc00f1d6300f49c8456188fa3c12298c03d014e20544058530861701cc0ee968d0616158230cd41320290c2e18586188a63002c11d85309d53062499a926c9cc3019ca5580452586542a565c28f24bd217e23184a9229d16162c295c883d7019c7e74059aa8e016400781eb05aa20a601e8f0508fa3c420f5c03d081607ac16d85dd1e0a1ff49c88819102611eca768867116e1254293882922f601cc4a38f0b0bf20774b4691bd221a0ba418583270f8618647b94829a58624dc7ab41eb8d3a00f420582cd1936217c7ac8073128e07ac2fc807303ba5a342b0910d06163e1430c95031ede204c2c691288c4311f40c142cd80ce52ac96041eb9eee11ec0c1c2d51e09016e288965e80b3003c787803d05b63c14a7687670ffa177440988b7092a149c2c084ab08f64fec9c8881910ce551c20580591d4a3a9c7548eaf00e624dc2828545128e24b4a0c857505d243fc19387c31d6101660078f0f007a177440988b727f63c44007803d1e1e177440988b7092a164416d8f0529da1ff4293891b0b7e16cc9fd881910ce551c051840b00b201cc49b894728320ba41928327051e0f4c107941700b61ad4166942b14ed016e1738aca80b3003caa38f0f00b600f42ee8813116e12542c882db1e0a53b43fe85272722205444c86211c1e3d7402c8f5480b700f42ee8813116e12542c882db1e0a53b43fe8527123616fc9c888151052202c4088fc51032219c06d8183126e0544a0c82e92aaa0c9c1e9820f00b629dc3668c9e830718847ae8f55224a06dc0f381831cc10166027803d082216cc051912503d607b482c914b00460162aa3c00f1e1e00f42ee881511325a52aa0c1851d2554f63259002a61313dc98453c5918a04dc9e25501833a59c202dc18f007a016c9cf548387764502a21c1a70a9114c602780a3123614c488b40df81be01f29fed4831031162e20482430065085e2c583d7042d4c061bf872ea53b195427d8876a50b1d9c82b5009a0121772091c47d024547c623e9646a3af00f4a38517788f24c02329c6532a0145ce09d8831298d3d9e1c0836c9e2b189c36e4e67a9024e2a70ac15f116d32a601e95ef11ce16cc45b929d04cd315ea0c828928a1203665491d68f43002c9a9473581a6132235dc5970a0a451a30cc5f90bea165c28284e309be15ec3d086b50dee176439a456183ba031a298c28f22ed0b3635a86bb0c7d048e32586a4801f003c0918619009614c4166856123ae445462b911523ae14c4166856107fe0774a05960b05d238ec76f8ed71daa13dc23e864b23024c9c45a88a3121a12340e286a70b0247c22b0c04b0ac23b6488a96431dad15869b4940b03ba44548eb80c3284e0ffc76b8e3b1daa0db427b84790ca222a444c92711bce06948f28c94859b012c2988561101a14c478a856123ae01ec1ff82cd1cce38549fd4e679ef2502c7ad42cd8a623c542b091d700f60ffc47382cd1c2b22f445a8913230238547334f158ac214c44068561222a14c403d8f7127f622f445a89131ed6385623e840b07fe0774a05960b088a0ba457f91bf28c61b7c3c684ef0b32) (ReplayFast.packedGroup 6 0x102c04682d3055a0adc9b6869f26d20ab4169932b2b5249b4b148443070a099433a867f2cc51a7e046840b22624c8c16982ad056e4db499583050602019cad4809f08861014496811d24da07cc1b6838504ca404c33a867f08721a7c234408da646102c3c8808d2d2d1e4689882e12d1a0adc051840b2ca606d42658790ad1b102c8678f9b08e20b849959131060a4c8c04f96af26d21414b4694b9068e5ace2218153080a0e14234867504c95abe867932b22620c1418093232d4f0b84205809f08861014496811d24da07cc36b850b0b465a9a3c8c79116a95aa6ab38576ad1b141423885952d195a9e23884690cee02aa3c8c7911bbd39fe73f95a6ad2f0aec22156958d46156495d568f831e5372b46c77f0155588e2c79622ad1306b453e5687823a0e2c0a9567d82fe06ca98ed31d1b1d599e25e80d30211572e06880a108e2142c88f95cb263d3936726818d1e315506aa08e4cac7f11345435583834e560a9bed37d02f9582e2598f6eabf30d8c0aa55c985560a7c1b655c794f61844548494583722514a7e554d9d26064c78c551398d2064c652420184023c32a85c411081e53ce2d984ab29e50806490820128570b849b653c788f2123a9bac84f050e0db265accb518b94db636a82af0baa599cb1651e1867e0d8c8f0496188e21a4cb2d89610a954cd623c848f08f200f445b88b51172225c405885b0822103c9f28709095a194a8f0c361063146ee1bd805723c202e413891ba8f171e2c0bc525f9e2616442c38e8e8403080492f531d832635aa97cd4c7022e20c241bc83702754a36231854c9b8b11f46e24f9f8cae3e7a8ddc115076a3f827e3c829193520c6418813a92c306044b04c9381a206640834201840236346498fc71e1946be44c90ff917251ca7e3c8291e1e3aa48678f089e4710fc2194c939b1a08042058c931d220ab46c9c14700860264a85809099270b4c15d847f12421b547458043007a051c1a0809105d2015405d881f1026225c052840f030212ac8dd492190523c3a40ec1431165203e04891c9068d080601e880f103a32046c8847f0401207640781fb05a620a4205804f055e207449086d50baa58b49de83412cca099c1de83f704820c643ed87cf24b6191c87f8444924311fc01e8c83040308048d795c8903b0abc02781fb185a364c36a85d52c5a4ef41a0966504ce0ef41fb824106321dfc3e7925b1b1e43fc94484791b15080623f803d03fa123c100820b84164f1a407c80f1902364401e847f2b92204c0528181112e013c02b9473124222e401693e2901f0b4c414803d055e324c6b58e9318ba11fc36a95c90682203c40982e9081e029440e84ab030204bc9464c939b1a31ec157804f05a63c8c2ea826704821b5423f803d263a3f1c0c080a5102220547e4880b19253f1e169803d25f23f1a98ed1e507ca0d1a97cc47f112e5722791c47f05a6013c1578829007a320cae48813112e029420881810b663f1c133917d025e05041209513103a476c79182e907ca1b3c19f489f8eea1bda407c895113e3f244078c93a8ce4db48f048c383823fea414c1e110520b64649803d118645dc6d9528b8086025497c8098a4db0d041a383bd11fe52e2649cc9303c220a6ad482d91051324e16c91b705b2324c01e81e1126e4e446d350fb8bce43ea467c54f294a3fec7e882791f46233cacd51f19f464c7447d5187a53e1cf43888268a2e30db41818345221b0f043604fc78822103c7b4c5b309564a2a181c3031ed13e7e01e942a9f3751dcb1f4f69860e0db2754d5af1cff43543394cb5831e310a48dc06f077e246a650c19318f931e60be80d70ded0a9e1538340928f0344ae3491b9ece09a20f0c1e105b2230c7864205814e204c45b88111f9211fc94191e9040a528a2fdc595240d07860f085fb123611e463c491b85b2591a42ec5b32bdd17ee0f0926d00e647b401e82d92669078616c803d0ac20c6c30680a7221a0784780426d80e217ea0f0c2d9123616cc936840b00e60784157826d2a9a46f441486cf0bf2251c361863f02520f348b8900c84db00f40538073080a2054405881910ba1ff4255891b0b66158404f82e906020c241829353001608ec9cf8e1b009e09b4019835326e90786936807305b2246c2d981d708160abc650954d237a32d436785f9128e1b0c31f8129079a15d480681f30e6e078265ac03d0ac2075c7574ca1807a15840eb83091d2907f623f88b7116a22e44098fc9101647d48f481fd25b1324e16c8905807a45dc75443e18f1a461c3dd87bd1631075e1f0926d03ae1ebe205968687c349b40eb913124da0c040eb80672ca2490ca558fc683af49b41f091e303ae0c24a1380c30f5e485c155836c8f5f1ebc93683e10612582c64982d90ca200f448285bb20b23e6a3d7d26d252e0f8616c91f107c2194401e90b31e410f868f882d9192649b418d860d07c20abcafc8cb487c318348f882d9192649b418d840b06020abc65a86d90f5e328401e926d05b247c41748301060a39fc18d8c93196a0fc40fd840b088a029c5508aeb156620641d583e110ba08f49a94e7f83ae0db23d7c2af24da0c6c64982d923e2183465a86d907e248ac1828301013e199c051840b281624b403981d103ae497420287370f5e166c1118477072a092c12e825f06a600cc31f80d90bee1bcc253866508d1))))) (q (q (q (ReplayFast.packedGroup 6 0x31140468ddf24f6310c65a94dca4f74fdc93d93a11c2d49ee9fb84831bc23e6c2484ddf988a377c04681e12856326a6efc08d03c201746ef939f285638626efcddf27f63e6e45b88b91026225c40591f529ee038caf04c45988a45547cd8c45199e480602e8e309f3733ac622cf9b24020234b438c44a4a322dc9fd5201a7424fdc70b8035274250acb418e189f373e6c90080352d063ab2900d3f708460234a158e9f23e7112c95049039832120c02e91f3199e2024405813528b6225c45c91d91a5253dcb4b848f0b6612ac69985810efe58ea44dd3ed1206226a8f9c05d2401460ea8288b7117a22d448988a12576135424184010cae4aa499986a309de13dc60e878d181e079c2bf5155811a30627cdc08d18c13c7e93086909d3b4e9c64b4e31a5ae4e949fd4df5896603b4938490f83ce581a3d7c05d09064d92197d005060b4944b1541e589ee3a740f280c4856f0df414c41e583ce38c2046c08d056e4c8cad496b9087a3d6a046c2b72b520234af28d31011a0cbc0f282b7055a4cacad483052d6e3e0a182c08d065e079415b932b055a56a41829629070a4c147c143058f5e3aba046d325056e56a4046832f03ca0c147a841e5856e56a4b5c95e51a62019c15b95a903ca588499d8e9508f210044878dd9916e239a487c81302be43c46ec41e5ad7211e420082b72b523abc3d781e5092222dc0af8e6c8f5f3de4ad888b7102643c470d47998c96120c352890d121e215c452927b26a50ade15b832face24caa15bcdf50f5e579467587af2bca4c8c21e8df51a3e0cbc3d795e500ce37d4156932b0f32050c0f2933b056e031c0f98d2f077e0b8419e4799865e1ebcaf280671bea0ab402286652b663c7c174832f0f5e57946fa82ad26561e64b148385260a34ba3ccc5eb08fa195c35289132ca119961708d2e865f1ebcaf29323087a37d468f87af2bca37d4197933b0cca3e6c6954665abca5a9a197c7af264610f40338fe7055a011478f832f2d8637d403387af1fce4c8c21e95e51e3e0cbc2f584010c96199c04f847d055a011499595a90246243c48988a5117a4aec24684d50b0247cc2c8858f10f258a46998d2909de15dc1c294230f32098c1218664865f17ac033832f20293e6e2f584010c9611f4ad888b7117a22d4b3193269e3f1ebcaf280671fce37d46964ea5a06a3cd23d7d325008a0ab46fa932b2646019cad487af248a22b416f915508e644c4060935d060204741b684431f5a0e141a3826304ca06bc12183fd0f26588421c86ef1f4937d69918f1f1f3610f475293231f36019c21e8f1f055a4cac8c193fb116e37d4409933b0286079415b80c703e60efc19e82d305c25504054518380ce3e6c991843d1e3e0ab499593fb116e204c86896bf27f637d645b881321e237d27cdc08d1d323c7c156808d23065a547cd93fb116e204c1829550ad2b023499296baa30711f4046864b27f622dc42b8ef328320ba416c91831e093c7e99582ad2d725af478f96b51d593c7eb5e80672d723f9c156932b2d2a4cec0a181e5056e031c0f983bf067a0b4c170936d1e3d5a56b5e96b900ce3f9c99582ad2d2a195cb6296c12c520e149828f7cad8b11f4156804500ce17ac9b693fb05a622f448986a52d870ba4ad956c180ce3f9c7ba5695ad7a5ae4200847d2b6222dc45e88b51026244c45090f10cae4aa4b6085eb2d295b060338fe7055a4cacb5a8e2aad7b3a2cb5c80671fce0ab499593fb116e204c86896bd2d7f4cec0a181e5056e031c0f983bf067a0b4c0549339233216cc8f756bda7f622dc40990f105b24db470b56bba8563cd2b5cc08d1de95ade93582e10bc2040c13242b7855a0adab5ad26b05c21784acc826483cb4cac0a58143013e019c201804503c956cead980c6ad67067c9145153a2a6084ab57d2290086024c07e94d2a027204c80956a780ce3f9c696533ba6d258a41b0933a865f0b4cad483010c120cbab4bc59109255a1e87890d5a1aa4fea562c09106c657ca197cb27065e2b12b28c8bd23e556ce048968706794db623e8f0500024fd28f9d5b11a55475609084ea8f5f0234689445588021152199c90326710236992808d2656051473082ad008a019cb28840b2c7a56cc156932b2646019c8ea83010c4a4db2046c08d22aa019c92288ad08e647cc456932b223604749ae80670082115c16f92452b52027c0f981650066162c1fe932b023a0ab499187af0816019c2218fad2be610e41a383851f4a0ccc37785e4a3e758840d751558576455402080670122491488d811d2be63eb41c282df23e60992046c08d1a111ebe03396972bb650ac3d79697855a44c415b840b06095a362c7858319d95a2666792711a510c16a1582e12646110c1829418acc7244c4509694a9e711f423d8d3ea8ef0624724467b8ef21e0433d95c0811b20a4787808d2646102ca7994772d2e4632a79c08d2646102ca15907ca6db019c06382210689404e45b95b0811b248404682d3081644c49918305855a0adc9b6932b060a0c0403395a9013e110c496811d06da49b41c28265202619fc33a84392d66598c25184e68f2300f44098897014a1044207818129e502360469131055a0adc3c880670182079c17080a320ea5a223c8c2ad22620adc995808d26460b849b683050602028cb5381b514fa1a7e0c781931bf1023689883012646) (ReplayFast.packedGroup 6 0xe425b84108a070abc046809f2cca09948be916d04ce474c1ab81050b164054060824106d2300cb00839d17ca12a43c3936b0dee1eb43b24421811a019463080650c2e108403281e5115e140c16c82d31d260abcb16924724d6452c25f92b68ccb4e54465442180ca108430bd3f71d551086210806503ca108c34e861705a6023402782af1d261b542ea8664915f01946754617884201940f2850319e2023421186168ccb099c12189468a0700d446244b7a3022252210c06508420b64674442180ca33ac01a856083c3460445a406580ca0794024933f205e07840468c830906100463e858f091a22d48c08c51266656fc63f406580ca07840f28423011a0c6c2108503115e19945f493fb116e22d440988a123fa000405284b72a252fa625b8cae915f108c9fd88b7102622bc16c936d2aae328a457d07308d602fa281c08d183e17ac28188af183510860288483011a4efc8aa8beb190611b42e984211d3a12fc26388b710262fa416992b7248d2fae9fd88b710260b645f4cca1015122be2c791828fff163caab8813116e5412032c06503c2023463b808d22aa39fc63e47278b665a4a30bc2af009e1a7436a82e10baa58b4b3282672296090c120860b0c7e2f9439e406583ca013c211808d115e111c0f0869d00ca185c169889d0e4e56ec64647278d3a108c0f2804f05a622740f0808d1052320c2418c810bd628948d98181030a572c62846178906591c9b68c8c80cb013c211808d088e146406d869d182a307c2f58c3d05a622745f48c210dae30942c89505116e22f445a889712261ffc45094d90c2e47f495d8beb0002019439392ff081d30860468c1f182a5a846104c3d983e17ac211869d187a3084170889d178530f68cf953d00025a7c48048af811a1a7421181e503c222bc23886d5009e0abc170924d0baa197413389478482182c8ce48af915e023464148c589063c12457c08d18ee20a4609489da03a54bc1fe82668e67192c9cb41e18e66579439981e503c240bc024933f09061004922819f1df63bdc3d7d4df1c891cce0f284830e66342494493f70f5e140c7b647af8906342494487af1e112136236884d0bc24732426c46d00a2174c21084bf098e4adc92647ef81a206c23d7c733277e0792399c1e10e664fdc7994733890607843998d1325123bdc0f2808d08e21b54211869d0636013c17082af0baa213492647339a2600d4b418f348ccb108c9af4503884602349af44b78bc212d623691cc83c307940f08049267e40bc32b80db09061004922819f096a195c01c8f191c924fec45b88970f5e21ea0f0c4b70cae00e40f28483080202349fb85031cfe07843f793e105a6204c43d8f191e2e0294277962d03024c2c8cc44b5896a4e9a281c6570906342c25a93fa896f079433293f70a32195c01c80db09061004046873303c24f84409889710f60294a7b8411030a1c2424c84b71182231447785c10dca169c28191912bbd213613380bf0cba0904aea4733a7ee102c211808d109a11143998d2c909b036c02e884d1a5e00e420093fb116e337444b93270f5f53dc3d78410909b013c9fd88b71172225c40589468e670abc36a962d0baa191cb3292cc8ccb1ccc28c82d30cca1fbe01c80a710264f82399c2d30a32079406d87328f5f16fc2db93088e6700e420087ef27f616fc2db88b7116a434444b93271142232ca7b96390e92126445746a38b664dca2f7d4552c2112d645b88b51172225c40593e4860b017447393a525ad0796351808d206a22b4af2845908e617bc42681e51bba378c61f832f1bc107960f28eb71d4231a41828ebe83cb100463181e518ce317c2dd84b524e2227444a890727d5079632584010e663a7c2f5962b23f6228c3d782e928aa0792399c401065e1ccc44a88a123024cccb1c8e3509aa30f2631ceb518c60cbc74d484d8bde376c35182df0bde22b423995e5080202344268c6318be49c4a86889518d64ccc668936918c9213635185ef2bca213474388ad08e611649229271112a226445088b92c72545426a81af187b32d4747484d8d4617bc45684731d1917be35188ad08e6116481a808d1c6221342f793f71bf521362418401189a311c325858f091a22dc45a9455114246046248c3d196a588426a8055084d17be71886a3115a11ccaf29035090610042f78e09264638822f7ce310d4622b423984592bca120c200864b27f622dc45a88b91142202caef96390bde13544268e032666537c7028cb51ba5213644b805d0c1a100418d803929ee5234208952b026e04cc2df82991096213482a90911f765154a634e318d46480424188ad08e657940468c7728b631f2182c30524e133461578cd0996b079c97e944e97cb1b648ce4a05870a2f92481c05308d61072351ccb5120638c48aa44b58cae17ac01f8483080222dc45e88b5112e4aa448988a1081e104424c86a323fa4aec25a85b50e9a15645024e31a7ee34b2481ccb512064552668c6d924560d0418088fe988b13ec26d49038c1a32d4622831b00ba00e493d89030a324feca9588b7116a22e444b88a1101653dc20895df2c724b5caf087090bde4f14a63490380ba120c20089031c62335c6689325a7f622dc45a88b9112e2284405936326c14c8ead38657116e22d445c8877112e4fa2481c08d0daa240a93dccb519d5377e2889346996b)) (q (ReplayFast.packedGroup 6 0x2eea5ffc6150c262ffaad0d5a11ad55a9e1ce839f01a2145498d53718a224f5442c81e926e1251623f89452b5d070e02b847f0922070ca0356a188f246caae0cffb27624f1a33bc7790cee1e04ae0569f83b2077cb5153e3912e4f8ab4ec46d27555a6e0009470ad2f018c9745695877e0fd2b49d39b28e50cce1999504ac8b01749dc4fe3822e3f8a186c30d018d474628a851323a1536e3a5877128d351a41cc545b84e20c7414c53cb84fa516a1f1c38306d90f7e1f1835b07bd2f96787876d1e1122969e58c6110162294684807b29b65912452c8a52bbe179c44c880b084601ec7629693088a3bd401c946708220a3c2d986111e1a2f94321929f05be0992b49d5e51d89591663d88a52bbe226405b84231d8a00d48d6911105b23c3cb228ef5238f11b48e356458822184410052e9a5d24ec4ad8562d808e10f4036809697bb1eec5ee52bf88e24afa02cc03b00b109b6151826ca18b0874862554983f65a6a9b1c58f2c890f761d383dca5531004954493d891624f297bc5cd25ed4d0e1c69362a67703449a1470d8e1a4cea98cc50d26311aee0ef86baaa3301a4b4e532185c258b28a8c1292a91049609293208a7714ec8a8464f8b7e193a98dc0a1263519e62018678a7ff121ca8c53e19cfe4f829a4c46326914d663ad846891c34d64470881127fd5a1e0e8892cad074eacaf196718e3a133261ec479187a3fd2467cfc91142233ab34c5551e150446031879b0d821af417485e7022159962448fc910ee00349745233813248cc1288106acc7030ca13925caca306dc0e3857b1e1538de71b808d1ab544a64099128942f0b6c50b84929d8f0b6416a8ec6ac833a24722562b831a391ab14c43d00da0ad42ed910b245a543a7e7c06d1f9d58462209120abf340d46f14945916e251445a48af8b8a22ba2e9c04d0ba54bde12185ff25ed57763bf965b257d4e9624893a525b157560d29244854f0b6c8bb406fa3da01bc18486cf2cd20a9aae5c829001d4a968f680732549081601a8204a77311e49dc55bb94860c3aad9c6bd1486464aa2fc64b28bd56a637a86ed0999203ea8e8227101d4d5e2459356aaa3100c036843d0066091c885554b9d123c2aaa4c56b208954f623f94710002501aa89c76d1e2548ce00c9232a98b4a7c08348a7aa76229c2f5864b09061a92a60d2871c3137d601f8df4a9471ad41e587a898170064010809497c70ef41e4823697c32bd45f08be30f76302a5f1c7b317c5302e3e08c0aa8b70f24b004bdd8f661ee45ee54539d963b5c2598de6a89f0cc41c49488a1c343848124de188ea3782a1ec05700fe4fce8dd92d8a57f1dfc95f40df806e037a9f8c6c50d7e1e6c37147a185b60bbc3d053ed893a10ca9f5d66128594fa628880a1297d251641d8fc912894f9603684350c460252903c599240d4d9e286850f08c61e6c364947b0d2a1af43bd9366a78b06348fa539d88e24e729b5c067018d16be14285af0c0d4b1e0cc92c6a6cb0234100434f869e065c41f8870a6c71f94316873aa6bf048421681572642181c043808b050a00ca9a6c38d0e221f9c39e5347845a52e41fc83bd06814cfe3e0934ca6770dc4851532b8c5a403a10ac5a704294c8e26580d1123e0284811804523824c8c081814306da5a8c120826900661c7489f53238996034481192c50992127ca624ba397462e7c3dc8b8c823f047408f80c08317342c665818b19b94c2e2c385831ee52bce3d98af2a6130f8458e52ff9ef616347b552f78cba16c2966c36b2bf14aee1749406a4f7017423c8fed092149364698f129f3f0b647cf5247a02a0f240604cefa48e59046775247a48e34dc0c78e1ea48f06440c98cd4a407011497b8096a403159423451fb8bc2014c13351d3808a099c1c196a3238203528cfc4710efe51ea8cec1a525a946660c680a4841700d423f923703fa082ca515191894a049406c518380964fc28aac7130e79424616a9556a03b4fccaef501388b611641e083bb0ec93cce21e95469067204c23f82d90c3202a4003818110653c664098619000e057a75ac07308693aae237903a9d434fec45b8f0510ae3a7e0028fea9d3b0b8415785d504c93a4e23a903a9d1f4ec49a54e3588fe015caa54e318cb611c4a004e2f85aa4e426f1c08d001d37860cd92d48ba711b42e9843b083937762c195dc9bb722dc45a88131f924082103c207092533c623f9385092533460448085006532d601e92b9014e0604a294ca188da174c3484c8382d206c246cc58f007e516c259844f11b131fe23c945a98d701040584c6788fe4e144734c65806e318e14a952a98c30bbc9fc4c5f916e50f445a4c3f91764e9a61ecfc9116a4e9a612c47f2a91308623892f48ce719cc4099202983711cc4564beb830a404c8fa4be9807653024a3c13514e9240e22c817e9197055c08348c582120e1408748c188e24ad43c08692915f174495646178c1e19b22d6c8130a070b6405444b98876079225bc805118212e2210d0450a990cbe2d6860483cb176c4814065811a019462e84212bca10840f28049267e40bc0328483080212dc1978ebf1d423adcb1586571146229444b887b117253dc28d848c865f3a441978e86896f12dc21081e500924cfc0328e92896f10840f28049267e40bc032840108461a7492288ad05be067c22c845b1d1a140c2d98e871c5e) (q (ReplayFast.packedGroup 6 0x270455d8613164d27061de82891ecd16be2d78335165516be0b88ae50b5e27045644c01967207ba5dcc3bf07ca56948cd4ab38b520a14218860693830b0c56944158cfe105423b47a9845a055a2d7c01b04be0ce46004303844e03ec0a7405384b20cec590801b80360a7c02983e507c5014e00d82ad25b5006e2d9860d2b320e143d483031566006c2018053292e116c5de89c10b5e099c19c8153050a45c430449c1860656642d9801b215a014ca56926d17720ce44e0526d81f606d25dec43d02ad270618195990b66006c8568053295a05c4a4b845922fa05f44e04bad866a0f041f3952e80372acc3d485b30036092c196833917722ef45d695cf050a021c2188f6700f20efc0624bbd977a297a5d6c3032701006e1818bad0036013cb654bad8b6645f48b68ab306061ea43069599070a099c2c58031175a054c1ab926d0fd252e41e0957b227149b6133824124d944e619a87e90b4a168c22191a926324ab42bf86db26be44e25d6c5b304ce090418187a902e223fcabd94b907820ef49368bad2af303ec7d64bad8b6645b48be858b04ce566492281772d5227045d69578ad5318341fe86cb259a34142dd8f0eaaf318344e085d12352151c238952f8d8a1b6a4e0d19b2b8d0c0e3d485b302e20f9411082271382115c22c817b06060e14125825d06722ee47b3828b050a2854019430384420f942d9838522da0304a978bb906820a241818318aa5f16cc8b689c108ae0f943d483351ece2974142904c94bb0e140aa9255048256024e0c3e50b660e144e08339262229729ffc57d166e3c2a559cb010c2a2aca9becb430c2a2df2988c0ff21eb099c1208f6694bb3d9c120958102a928561ac86ef01b127062d98bb907ca3d9c144834105c209741458241176e5664a4b822707e208b43d4860d070a47dc87a8359211e281437786ed0c06486c21680d9288e3c4c7878f0b0b76161c50a8bf48f5316cc3069599070a007c00b802908ba11944e08b9d04ce525c170832d06722edc5dc931106b2423c375854d2b3a08b41f283f11ece43d43d48a5d1e2543d630090f5088d4c464e0846708ca11743069599070a0d5c8fb959d0a8e15343f094b90f060d9c37891710c0947de0a3844ca06f56744aa4b9d937a18544d34b718f663c4a5b7c58d1e112d365ce861116992dae5b58b6f0f722dc259cd37d02ed0a161428b38977b18544ea4bb997722ef46004b87870a101497695ce967f55e44908d9e96730a2cae7417187760e145c38b3902e2470481b49d38a5a14ac5834171a3ee41a41c283bb073e0db459f83f3170e2ce41ce81710dd60d6407f921b04de57243b086f1200e45040ba94b926225664ae7828d08ae153451b86c12d9a274a51bc3390db21b44a97882093a70e141f983592b920c6cacc86c10c064ffc0ab807b171228dc52f86fb2d520a744e956a98a5a3c229ffc3f32b9218a49458156a3ef0e141dd839f06da09bc3758359167e0fccae487610de2401c8a08b87167205d418d94b9262241a4acc832d050e0cd418088212b9e07dc20184570d2e179430696a90fce055c03d91f7146f28dc4ec8a690dfe0a728fbc98f0df60a744ea4b89935226cc4e189bf0e0a0a725c3d6d3148d2cfe110822716735b541dd8b3923ee0e7259cc45f27fd2cde59b8b39170e15745c94b398aae15545c44b3796722cdc2a98b3e80e301c418080c6914b363478088a518f55b6607880ff2b32573cab2897712ae5b5e2948f08adab0e141dd83592da71bac1cf56d1ad9e2a342938a88ad9f2a5c5858529163543d614690f50c0258f2b66c60d0c055b2e1c28359029e1c7cac056c99a124b364908ef4854b0e141b682a5259a09fc13d95cf81fe573a45dc74f217e0bc41db483d907a22eca8a53f3902a202c4088fc9006a4fcab63c8e727365292779c4f10b063bcaafad5f524e150263318468a7ff1164b5352bd80e6161c3c793fb28124af49ff56c58b461dfc3c848e1a3765172244c48911c15a4e031969323f9215623c803900ba4f1c9dc88b7116a22e444b88a11016103c0e2807f095a045c1bd885509b55b0e39c900f0e1e1a42b60c47f03725afe05c8fc92b5f22d4ad7401190ae4d84178801126a95aee0e09356aabb019c0618093012a491c08f955c926b063449a9439278a5aecb5ecef5088231ea49ac6670b1e205444c96bd18f600d449a8ef52b9653dc25994d51b1924d6a40847d08f211fc7888f01126a3632b5ec58f1d16204c45b85831e164b0ca398d8cad77163c0c680a9278a193416d809b9d1631ec6fb809b1d8946ee23f889511323f2445088b91ff652942aa848ea22f3f2440591bb222d5ae643996b7916a239a9c9c2d927254f6622180988e632a543988a8f0dfa1cb2398ca9527b22a5412c8a7b0e622a4c54a860d0c262a1c54885a92d6e105c81f867d152e1bec39656b7952a528454453d9a9c62a02800c75b0f4d3fde23885050efe4e742a584ab030242aa779c4b32001171636985c4862f09f418b4e15813e3fda29ac58f0a6a4e9a6afccbd19ba341c6748a6388fe06e424893b11ff5227e4148d891de6391423f9473080238522e8c45b27b106ee0dd8e3314c6357a2e2c5c5256e1dec2e886928b8b1a5434b85d10b8a227a453c2fd114d1126202840308915ad626390ac97ff04745ddc56d03e52ee65ff8bb90c1e) (ReplayFast.packedGroup 6 0x1bc444d91ef01fe1b541c287a923ba02346af889f2a81226e1c28a05045a054a3c9d17d02ed1bc62a3814f0c5e0abc2d8919b03160f9498845c98482099a2a3c385055e1bc438f83590b92093c2d88161030256643c991a906820ef47b382872b9e115c89f85470a9a1ddc9a34793870a0abc378871f06b2176c12780f10b6205840c0814f02e20e141a083bd1ece2e1c3c9814708891bc62d883850de218fc38a8821253e090447f46f1976216c60c0814f2b320cdc19c85b1045a0f9412f92450de228142a491ef23ee051cac484452aaa3d9a378c25f02e2006c19683390b620f9411083f10de20cdc0b0818b028e4a7c44d814f003634347b3863f050a17f42018444913716c40b8801b065a0ce41f2822107e21bc40c5814705a604bc44d818d18a23d9c01a80712506356a44dc5b102e2006c196833907ca08841f886f10316051c1698385025e0db463e8071006a4a0c6c7418b831641c40ca94768de30b4c0c095992a0205ecad2942d08b2118c8c980c5248a1b0412f82e1292e1bc45d98f131e1e226c6874bb39a7234d4afd8d3a8de3080437845b1830205c41c285b108b22ecc0be80f102a52ece0c08bb3248a466a5d9c5b108ae05840c0814f070a2ecc502824b177b573c04381569767053c1c28bbc8b630604acc85b1176649148cd854d08be16c40b08181029e56641c28549177b19d40a98bb98496573a5d9c1812b3259dc5bfc38502a606040b8838501e240e45dc8b7f1ecd16c60c081710e36423c17080f10b624c7c0be85150f1116c60c0924504962ecc170825f211e1c6c0b095992336151c2e8845f0eae46a43c185b1050a23fa5d9d08f02c2053c1c286750fc2573cabd94b908be559c1e0857f0b452eb6050809d1bf239240c48d0a829f05840a74b7594f62a2453f8a95056f09c415b837d0dfe41fa0a7cb75148e053c00d8bad248a3c3436a85db2d912eb61c28b75029e0ce419d882104823f745d98f669737343478b8e4b2712063453e4b75829e1c7c1ab8b7496ff5694110965900a52dd619d8339070a45b47e98154967f2dd45be87bf16fd2b266fd8d0d032a3c5a378cef71a0a19160ca8df28663116c946429f8aba04fa0a7c29f0e2a0d5c1c28645029e006c19883e52b921bc460581548de356640b8801b053e1c5438f8357029e1914198822107ca3d9c0388fad248a419c0bb8bbc86633eb49228cef150d053e00d8171070a19147d68a05248a08b40a7808d055a302c029904b17590a7e1c28ac906b20fc494f814707ca03c407f9599066249ac17086451ece0904b2e829f04ce4c4c143834086630e14564835907e24a7c32283e501e203fc59f832d06623d9c120828704ce162c3789312967f2b241f8838506b24a7c0b88a47044256940a383e5003656640978645248a2e6ca4995c91ece0d04038825f20ce080459f8c8c977b2e6c1008ef897372f3c6714ac9870a2b240ab4645855e191c322825f17612c3658e8b0d0aba2a9a564c38506b22b240b8931f148e006cacc924517362eb65b98a8697370e145d682ad173619145d8c9c106812eb639e95890fce15225cdc2ad04be4a2c32383e70e792dce6868e4b030a3a42564cac902e2291ca5c838506b249145dc8a8690bf217c3604b4b96e62dfc2938b7496733a4472581871e2d2b261c28ac9055a055a592c08d02ad2b261c283e706b24a2c96d4793a48a1e4a00dc60d0e7e006a3c9d19b2cb22ce2378c4030bc916be300865b2d961b02274cb9f17362d2a029c3bf1801006e30681712b320e14936801b0e3e0d64523924509d216bc029957b2b4a1bc43c9926b0cfa47dc8cd8f13210e28de1c2871f06b203c42268443010e10149894793ab3249b400d871f148e13a42d780530de255ec922838506b205c419c8a368de3152481386f10a121e4c2a34a378f0e3c4cad28f0f17ca34247238f0905b206345af40538b5e006c127871f24da014c306838507e21b5c56485a9146e2ef42f24ac987e20f9c2d783851592014c0ab8087209a3d9a2d7c171159249b419c85af00a62c9400d860d0b522eb47e98bb117670f94a5a4bb18c1a006c2d48bad070a1c7c1ac80f104c2093c936833902c24c4c5c38403113a1b2c2f24bad85163d9c30383e500da52d2592cbad164a2ec25bccb430c262de25d8cbcd0c262eca5d6cbb10c262f0a592c2c3159913a600d871f148e0e141ac80f104c205c4564926d2b322c942748675810e1ea2274c7e9045a52e41b3957b0c1a055c036905f0cea13a437986f50946409c2d290730a9a19fc2f2467587821fa4306909b175a179433a867d227246a42d24bad8c1a16ac2e68baca137106c8398459213544e625487650ded2c963f4822d29720f041b3957b070a1c7c1ac80f1148e1834acc81571fa616942d18505164a110c20293130afe1174233842d0a9a19f45d64b25870a1c7c1ac80f12b32100c9358bbd26261b6ca3284670d89006e93683390b5e014c00d860d2b320e144c0916d22fa54bc07f835704ce162c01882412d962c94b66822d0fd252e4abd96d3227252b42d256d39fa652d2b66cb150f7223fc78956cb87823d9ab54d57b044223fc12096caaa5f0e140aa838524da0ce4ac082411ece0f940a9526d9592014c1a0801b04be2c828b8c0f10b16573c2028606964f021c21880c500f12b262d78053066a)))) (q (q (ReplayFast.packedGroup 6 0x3b145a08693164a2cf25a0cec505ae3c3a592c6d316492cf67898a9715321ecc54a4b399d8a16cc1c2871514fa0b5c78786930fca1cf2589c3310a4e2a94196830b2d96006c0b88ec516261c5459e934316722d6a59ecb6d16ca0b0c5ac4b139d8a5664547825916262ce616b8f0f0baa2c9616a8d0c96272d7c5aa8b6116a22d3c5ae8b410e0a1ecc45d89272b252c368b38b56955f1bfc3828ba4954b089cac24527aaf2149a502c37d28b5149e2938aa5045a40bc5024aa58a4e40bc9c049a986fa5282293c527281e02cc3c387df065a503c5494527865a5b2c00d89a907f2089cacc8a8907f2089c1168a97253e2a342938f7314bb1efc3da8ba693530cb41989103142a297455282a52072115c50a89a9150d2a961c2910302ad2a8e5c88b3d0aae2ea254ecb7916f929e65478a950c2a29ea52ec3852206054a4d4c04b013a021c4d48032942b03ec0d74331870a0cc4113958693a708b494a49b3951a29e42ab8a98866305c47b383bf02ee5694a16905d0661250e39489039286429247fd37d16ed0cc61c2832d1ece5b2c1988152913f2e3c5c5861516890cc61df822d27fd0cb67b383bf02e20e140c0832d045a0cc4ad281528663566400d96cb06160cb411683f90fd21f84198889f0302012c056489fab32006cb65830b065a08b41fc87e90fc20cc47b3889f070a097cacc817100365b2c185832d045a0fe43f487e1066202743f3824b04a2240c33a89b902a5227e0c0847325aa52d2198c18123360cc436089b324ee097c2388696865b06047b383bf06165b2c00d81712b320cb41fc88ff2b4a227c8cd85490ba21dfc3ef86c113670b9c7878ec505ae26cc7278e95030a343a4d9c2f1177d227e47f80ff065a027444f840525b601b44d995ce9383552475349b3830226a612580ac913f26a47b383bf11fe006c196830b2d9626cc898889f030250fa44fc1812b3215243c190390f26227a4dcc35701e203fcae7858b08be1184ab3913893670604acc89a90a9202740b88f67077e23fcad280ff065a006c4d9845708ea11bc4d5800f00f22ee405649b3830240e24d5cef71c8a061c74349a991fe40bc0c0801b065a0fe43ef87db02e23d9c1df88ff2b4a06041c2809d01fe40e4056845704be09441258bbd12072edc3238b3891ff0cb49c0489f9d8a3a347858d8f1e1e18f62c48cf0865b06047b383bf06165b2c00d81712b320e141f4832d06b2423c37787830c7a50b47d287a98a8e3c2a31ec181140a062c059804b015e031431e47838302274cb67463d9d8a363c3c9863d1cea39c473c858719e118f63c984591e263c2cb288587154d0cb60b8801b2d960c2c7b383bf07d20cb494f81812b4a56643c1908b0afa559c3c987a90c7a227c463875520dd231e0c08ae72d9e0574732489f8a563c4c72487bf02ba2b923d4d29f16322c742bd850f20de2dc458d479388b215ea3c1c1812b4a3c2c2a38fa50dde1bcc3c2878315c22c1c5538b1b02ba14b472447838c7a155c574815d1c8d18f65518aab155e14a43dc8f728a8f2c342a38aaf0aa62a922aacf130b0e3c2a196c181224e569419645478aaa155c589432d9d8a03147858d8d1c8e071c1778a9c86170ef47b342b781820c3a143c3bd050e3d9a152c38501e22852146ca8d035b4c2c97f414f8f662e4a045c077118d014e3df8ba08037022c392805301e203fc0d6830b029e006c18d9599070a058415b824f04be09641468033010e055c1f28b7502c203c407f833505490a364d489b3051a1bfc4e094c904e626e215bc16101161c9402980ff035a0c2c0a7801b063656641c282b7065a151c87a83bd16e9151e157808f048e1124ae7432d810e45b40ab83e52b910ade0b0872501e203fc18d8385066e0cb419c824b051a00cc0438157056e0f947b342b781e203fc90d82850c7e112a146c9ab13520adc4d9408b80a60d5c07f814f070a022c39f86330c7a1cf431483f111fe055c12085c9010e0cb4146408b835a0c2c54a4053870a0554029838506b21bbc06c871f0e2a053c0d6908f0616006c18d959900f6023c045808702a60f9452e9255049609bc5c4830382c200ca0d6c053044e03ec0d78c1b0359014e0a7817100a60c0c0479245148e03ec38f82df115a5aa48be89028607014c92283850605014e0b883850a8e03c407d95a504422c940294547870a151c0a945b1811a33149b28d9e8a8f0e141ac871f0e2a1bac377830b02e2566411683e50442089c1f895012b9250b40bd87ab0f263e9498682d306722cdc5d18f8f1a8238a4aeb8f4a8617006c0b88385030216c42a3830b0f061ea41ac96a9113633bc38f83e52b921e4a3d4c30b030205c407895a5263e05f4110845916fd1e0e0c09244861706049228782854b0e147b382a506160d023c1c01b0a8e2dcc11686f1028e0f940b0814f0f06093c5c3844a8f07006c2a38b73045a1bc407f85b1029e56645b9818123ee52b4909846d1a1a2e6c72646f1830228140c545478b6205840c0814f02e20e1415785470c5e1b64abd92450f261bc444d80ff01e247bc3c183e5028e51f42224783830216c42a3924502e20abc0a7862f0db255ec3c986f1113647bc36a8625066a5664a5c83c10f52152438d8783018a45b437985090af63e9496684391abd1ea62a386d9030216c49228171055e053c317957b0f26) (q (ReplayFast.packedGroup 6 0xd9c1fa908f0f9e0a84151825701e20d9c1f98221045a02240a7c4032cb902161c2801b00f2021484780ff01e20d9c1f9822104820fd43ef87cf045a262c04492ed029e44ac785414f8aa247542a34089aaca00cc845899512b2155c7854085810a0e1400d807906ce0fcc1138221045a0fd40b895990a92022438a87e506b256943c18ae31c920574554408982e202240a78ae702e22b94042817115620e1400d807906ce0fcc116817115c205c400d838500f20d9c1fa83f303f608842968a9f0f6226a449888e50b26155c1c2801b00f20d9c1fa817115d21f54571414f81120e1400d807906ce0fcc04283f50f6208840a7852d0e0a1d2cacf893f127224ac43f825f0392006c1c2807906ce0fcc1108aaa84bf0ec486141c9935252841ad839902ba2a6a0a7c385003601e41b383f3045a2c6c1c2801b00f20d9c1f98221155a021404483b102ba2afc0b8801b070a01e41b383f30442089c11695990a92053cad288c6829f05c400d838500f20d9c1f98221044e08b4acc85490a523b140fd83f504de0d645d686f90e3e053c15286f1245240d40258e552436003c7318c611ac1053e29487b102ee00840608b2316621854aca825f06fa249c43a81c91b1d0226acc8b0b070a006c03c836707e6089c11695990a922c1c0428385003601e41b383f50f620fcc113822102e256642958089175e2f541d8815d0e960e6472488872b4a25041ac86f92b3d0226042852b070a006c03c836707ea1ec41f9822102e2566437d808906fa053c30a861304c25634acf4261ab320e144fe89fb17a22f4c38f828506b1055e2ab83b92ae1053e3d8852b0df6564c49488ed2b3e2b7a044cbab176a0ec40ae874b28d2567a042c385003601e41b383f3044e56645448385003601e41b383f3044e08b40a78089010a0fd4110817102ae1f54549425f8e52238c2c94157951a2a543b38aaf1361053e0448085003601e40b8838506ce0fcc11083f5044e08b4acc8a970f9e2a3445d8b2481130e1400d807906ce0fd41f982270fca2a4a042c60d0e7e02141c2801b00f20d9c1f9822714f102163068385003601e41b383f507e6089c0b895990e3e093c130835901e2051c39f8161243602143ea87df13720a2c2258a9c810b183439f8b7b09d211241424079829e183439f814f0662149c55282a5065a006c042807908ba115c044931314f102267b3832d06620a942938aa5029e006c04283bf061602240438b2711fd02261c29599065a0cc41528527154a053c37a801b010a01e4185871f04be0d6404486750a9210542d7408996862d8c5a9831d1d890216306903d011202140478247135a26bc0194079829e0cc42938aa5065a01e453c4087810e2d345cb4087810e2d1c3078b48810f184c30a8b9480f30cc42938aa50dea566400d860713a6053c30682a5065a3d9c1df830b2d9605c40ab86ab0dda1cf404380c500f210bc9ff473d870a1c7c1ac824f2b3226e2376c9bd136e269a355c71f20be16a48088405086210b4355931308ca44e20abc3850e3e0d64130825f0036181c4e986f5029e18341988527154a0cb4acc841b153a41ac808947b07f2051c59f81568c0f053c1988527154a0cb41859599070a181c38f85af06b1181e19683310a4e2a940a78981176e13a43068f67077e0c2cb659599070a525c39e835911361bb43028607085a1b04231857f02a608b41f481ad113d1cf637a814f0c1a0cc4152830b2d96006c0b89599070a1cf4116867510bd26065ce898090bf0d5c07f83851372162c01883fd26be217a39ec7eb23ee0fe237ac32d0662149c55286f5152516be07f860d2d96093c12c84e920be16a430285af20d610140b086c122e2116c559841a8deb006c847814f0c1a0cc42938aa5065a1f7c1fc86f50cfa1b8a37ad5990c1a0e140a382bf11fe113458986e2829f0e140a7871b0e7a1bd41988527154a0cb4acc88bb95121bfc54a473d8fb61cf237ac01b029e22ec37a83310a4e2a941968f67077e5b2c0b88a8d136326cc4da8a82917708b43f083f88deb0cb41988527154a2a520a7d59902e25b2c7b383bf065a0cc42938aa51176097c58686f5029e2db459d8b9917022e5c5c58557155e250a0a7c6f5161a0cc42938aa5065a3d9c1df96cb02e2566459b89b116d62a8c52e814f171d2cde37e870917092c9654189b3152a26d64a18a9893631bd40b896cb1ece0cb4198852711762c3400d8157136226d2551caa3175126d61988527154a5664586854911760b4c1968f67070a04bc1a4815307d226d2551caa31722250c5d249b59cde34cc70e8f73019600ec967921482af0cc42938aa52b3215241968f67070a055c1f496d11ee526c6acc824b02c226e40a3806d07f21fac1258aa5077e26c44da857d1eea1b4c1734b1388da484a4dad59923aa422c4dc8087150d26c62a891d5166d1bd658683851176097c1988527154a0cb47b383bf2d9605c4acc871506b2097412582510e7a440c3f2873f02ae477437a91d5166e26c237ac3bf211615f44dc94b7010e1bd425194d70c8126c62a48f6b136226e40438b4a936326c44da4b0d8662149c552832d0036274c54948bb8662149c552832d06165b2c00d817111762c4a4a1c7b9128522ee2d995991d8a2ce45928b5f16aa2d845a88b4f16ba1d2c3d98f13117624e47de8b0c964b) (ReplayFast.packedGroup 6 0x436445b88b51172204c7e488a1101646644988e471b1a5a1c780840100ba4ee40e291ad09020dec26b84d9027620bc06682c5002503161028d8d0416342418080eb1d160d7c78480c503864a1c0398e471bee4a6c0e88199251e4cc4ad2435f840a36341058d09060200e4238835f1e1611ec1f688b7117a22d445c8813112e244c46e88a1101650e405394f70822060416987092a161d9c3bc877f0f023c4c89f85870bf22fc470a8f110f1e1f243e383790cee3c04af081c51f36232233bc78f08f601cc95e901508a621922fcc2051b1a082c684830100720d7c78583ed116e204c05382d3112e50e40c0950b0efe3c4c3c084110b6611ec238866708160ffc03d84ef235221ec2fc8f01257a3c4492c844d2a0d17e601c88b7112e1044a7b8709116a228423d805d1fda071442d84d70ca50fb623d849086bf08146c6820b1a120c0423880eb1d16027c87b85970a0a13545f888a3116e4fec7888c21299e3c02180d5cb1e1d03ae0fd820b1a1208146c6809f00f617e41808df702a203ac8788135031e2664784881306be22dc1f645f983f6082c68482051b1a027c0c091f5102622dc9f095b11e023c2c202807307da58840d843ed9c621142180c20b1a1208146c6809f06023c24238835f1416141472392e5030a52f485592b9102612ac2d993e10a9a3c0433d867726324ad21afc47103f6082c68480391e1611ec5f585892b62391c86c88b70a160b4cb628bf08603082c68482051b1a070c9448e4708f6282c785420b840a36341059035001d0b766fb8151128d082e1028d8d248a22b42398f09018a070c4968e4703ce07440cf8f0b1d16495c6fb42059c6a081402b847f007201ec130952d09220dec45b88b5112e3f2420880b9017604541da827106be214443085b3051e3b14051840b05320b7c30685bb0c2a099422682dd0e7e2f12102c0391a12081410591af29ee038c130420b9a120c047848057040a4e7c745820b1c8e067423f803923ea2fa440985812389082e9588058840b082c72382050372061491b4205807208146fb83011e123a2c0d390ff05a600e4405889925b2519ca7b8411025e0a3c7b4420b9bee0c04784807b016e229488f81b70416560c74543018072070c75492871c8e3a2c6fb8e891e16545445a88b91f92202c49841c380720c046c693b3038634249e2928729a9070e1808d8d27663a2c8d792711bee069405981c31e1d0c0627b80c508160ffc03985f91e1e003cb64865123da3c44a0c924708fa4604174830122c621e444a858d0bce401478996051e1a0b7c1f6922a818b00e420583ff00f63c04452847913fa391c27b85f91e1e003cb648651246222a46fb8899200a104478685b3248a03140d280651e2127f603d88a51e0227f4007927b0cce285468492871cfe4cd46fb8e8b0b06552a50acf0100ba01ec452880d1d1603acad38df7116e22e4068819f00924f8a4fec40b00f61114452851913fa34244068e8b0b1e03ac57d8df72b7e167a4fec07b114a3c049438e7f1bee3a2c94781d1033248722fcd0351a124f1440988b72a2a3c2c4738f0113fa3b14a0c93fb05d23c4432d8fcb20163c3436385f90d7a1e6c92649fd9a124f1440988b711ce3c04a8a8f0b00e6502c8f68e8b2c323c424fdc18d126a285a4dec1e51e1126e60db89b7984a3fea4dac74b04bd26ce14a952c936312ac4d449af8f761f145c9473190da24a439845958b2a3fda4d6c0770c0210d24d4d16109191e662f582f10f31269e28e945e932b4ff4a8149818b6649da4a5d49102a5250622081e4927f45b41328a1523f124e60d792288a77130429d493188fe50f2495c2d51d3e540a48dd04708710d1632d859f0b4a09b63649144818b0c2413686cf055e47b40628345002a008c48d48ff875623967ec889e9193045c2d1859d03f614648b9472d844257ca14fc6ff053e232439648e386f21bfc101940d20c2428a46fc38d0e751f9e1c687e722a9231e1e0919291770f2491d489f8e0e0d32445c7132ba50ee62ae83b9053e55c4468894a8e2b1f3c1fa44dd8e2a222a095c12b28f104f6a48801a81cb045c24b80e509ba418c09e489b893a527213fc27f04a5221e80090930d2d217e05984730bc249ac930854310591f9615d91dc85371f94035806905351f960498095055249523c1c47f08fa331a3aec53d09911cf615782648e53089406046f580e65832378c2f709164e1a376c03b0f411aae2d3867591ea237c2e146078f823c4a2d7c9970f76263a2b7cfc1291514ae9ca95768a4f2af455c860f156d13a623f93850921119e01c805708fe1244a0382612a5a22d4138837b1f92516c05c884b085f0ed408a8874840b015c23f80a7040a4fcc8ca44158ade464a1fdcb1916361ecc58e435b85ae0b6467b43318c6218bc7ee4053971a014c5cf432d85862a0a18ec3bd066a0fea185c3c10f5503b601f8413096603b2181c75d1fe505c6022817085470104056428b8fd21b8a142c3bf077a4daa07fc2ad01fd09ee23f96b084c311fc9d242578372317a0e4c4672a7105c615085c881ff01148b68094811312cc6ea408588ba119c34c40798f2658542bd402b845a1fa41fd401b80360e1403c836707e608b41138085011200ac1508154805756642a4827b04fe03fc078830300565b62044c079010a09ec13f83850036))) (q (ReplayFast.packedGroup 6 0x26c4fd8e468417051c04c918d1b1a028c03d80591e1a5af40e7c1c326ca3b120e1c31b038501460048c7b028e010c74495e91e1612ac0288ef52a6e074c0e791a5040a2384780420580da10fc04b4051801231ec0a381990086034408380a10882554402889b91e0107f6684815f88fe399a02cc00918f6342423f80b702663b1409b8f0103863bd499e8f090276016440c881310ce22dc24993a72a2a16347458f0b1e26051c744962d1c8e0a3c0c69529064a3c44174815f03cb196c136413b85b604ea0e1c03d1f9645da0afcd09026e3c04762847f1e1e570c77a815f0dda37da0afc47f1a123b1478782db00b2204c45b84931032219c0048c7b267a3c242c78e8b028e58b4147954480b3002463d843d00b24e2c0548e8b1bee064c99e8f08826f318476241339a1236340998f0100c64fd4788813702c63c3a09bc15f1d16239c4db88b70372204c72390f1026d057e03193f51e22100423f800918f6070c78788e71372501c45b82e91026434415692171e26186482b815f00762f94723911f1bed070e03193f51e2200248e18c7a82c7196c36596b8826734246c6847f001231ec03681331dea475c78781631d16002463d803d23860ab4aed82e123f23c446fb93fb2a6a4a1c45b85b31e121e4413287811431058e23f91d71e1e00f47548f0905c251cc45b88130f2243c405294bd1bee060472381518a160344970413ba4e63c3a09bcdf701a220ca099c0091e6631ea064c04727c901660048c7b00da0164684846f1d5644f4a6993ed2d0501660048c7b00da011c20180591d8a49cc78782db271602a46fb814720e6025c78492c72c550166004954718f5002602c8d090012031681a8f0e801304ec74580c91e12031477a80591a1211bc04e840321d222e440580091b1a015c9d992e925ae391c78593711bed002609d8e8b02a23c340648f0921d222e440580c51dea016468495e51d8a0a540408133026e22f443388b710ae20ec86881630016002416b8cf526a60b3c8bf876b05da0bac101888129fa0e620b1c1511e1a031477a80591a125794762816300e604ec74580c91e1243a445c880b117a219c45b8857107643440e18f11052a0b5c1788324838747b4762829505ae33d403f808106560c940028003026e04cc1e98203059e0baca7e88812afd058e0a880c91e1204ec745858f00b234240628ef500f63c04452844b08f2017424788b7116a22e440592d71bee4a840b1415181923c2409d8e8b0b1e031477a80591a1211bc03d85db224242b477f8f01114a11e402e848f116e22d445c880b25ae37dc25f96b502a2058e787840126c2194424084f71e1656fc723415181660b9498a413b80b234240628ef5205604ec16f8ec4827704ec78680c91e12016468480c51dea48a40cd8e4708de40ec6fb803718c626cc7808d8d281624b478581b7107a48fa09dc0c91e12016468480c51dea48a40cd8e4709ee11bc2ed90351dfe3c3c780917b019b194420093ae8193016468480c51dea03340a88e8b02763c340628ef500b2342406488b711724344405902b05a63f6c2d991ef1bee0b7c09a91971d89032606481511d16031477a80591a1211bc04e93fb2b6244b424a8f111e163c4c2c085052482209c26f8cf282a3031477a80592082342209dc0c51dea0164684813b20823a2a09dc0c900b234240628ef50ba63c3c04e843b29a63ebc38e84bb08de171c8d493831e2216cc8f58df7009a01ec0fd813502a204ec6c6805725d64ba47238f0b0346554c9f4934905a61604199413b9d6a187453b40cd90be3c3a064cf0100f622940648f0d00b234240628ef5009a445474580c51dea0c149df8df68193016468480c51dea013403d88a5222a3a2c306844b20e60b7202cc0c51dea01ec06480cd00b23c04452844b122e41cc6fb93a103123a2cb0f8e4680b3016440988b727f63c4440c89070192031477a840309221254a39847b0b023634785809f0a0a38c441392851e1d01660648035014e02940628ef50276363402b847f006a029c16980c9018a3bd4a39952d116a22e40fe828f1f92202c7458931017201640db8e4728965404050850b22fa035ca118761241d04ee09d8df721e2016474596871c8d04ee04f818123de41cc33c82d91e1d03360628ef5019201ec066813b063611aca6181e482773c0401a80eb9f964e42066c0c9018a12e477a405180a2487c22c91d1083903260628ef5019a11fc23e84791b1a3c44780807321fa3c340648ec528320ba47e5900a8193033423c8f0108fa3c4423f8d8d08f63c2c2278f090146031477a938f06123a2c8de93c90326163c0db81e71022205c40d8e4703623f1442388db02c642c410984ab019237dc0979104819b3c2401a80a325123a2c0e185810b1a3c4c0c18ec5019a391c9e2881101d63f146fb81b3247e06dc09d40cda5123a2c0668f0b038616042c68f13006a060c7628205241a1142102c035116e204c05291990302479c723413b87e208d2075c815101620447e480cd1e164a24745803501b624c46c681dd125a4a2474580cd1e1607740e1858101d604ec2bc41c3819a3c2c9448e8b006a546c2478df7116e3a2440991991c8d04ee780803509aa04940e288a3102602948cc818102f2391a075cf01019a3c2c2888e47031a245a066d2891d1600d42c195152a36) (q (ReplayFast.packedGroup 6 0x1edc53048e99dee063472248c985aa2322470c4d525f923562728978919349fc7e6484b8c26263a217c45f2ace15fa17ac87311690a461488293007246bc207841100c611fc473901d280e22d445c90eb05ea3f24450880b2b6a23f490591e8853310bc4258298915f12148d948a98e42133a452c62f12e9226e147812f01212266259946c9113100c202844512e922164ba84050806110a440c031003a0094017956490f30074012955a8db7027c28794088b57010c0cf80ac8983050c03a44a18496097401943ed80da3c8a1e3c2fd28e909de02384590a1a439cb38841a824b051c0a28047004204942cb8229044616644409229012a21e422c845b08da0fb420f84a12b52133406c942d078e0f0c2bf889b056a3e9c7e9827687db011c0108095110211b422c83ed232215fc3d2818b056a025436d8fd304aa2d045ad43eda85a035c1cd920e824b009c0a38145008e100c09290e70836220426084a10a0a508c06c85ab033a0fb2092c021028e011c22c846b10f2077c8a38579024a10d404a93e5083e56a415a8fa69103011c873841b0e3a12842664879828a011c01096a30129164e050850b184104e62c988e9027121963cb876490c320fc973473582161cd4083485f8baa34b242dcff5108b4ec49fd483f81ae186a41ec36306b2548a40dc5d50bc2206c022844c906711ec64f47db8fb6237a417ced305de368a40dc67d15fd1fee1fe901104d11bc616d86f105ee0004804427789a61b8c360427584ee09d43fd4817a182253a40ac6850fb21e1a407c5a711111f262a192488f430e2419d90c68f1f1854502476b8fbe0e0419a94888dcb19ac38186152b2a24bc49488ef11da170437295968ec313a46b9472f85aa37a238fc9ed0f8227aa376d675005a247a354c2d519d114be354869f0a5e342a354d65319d10356050806901a919ee37f872e8cf31d64824911f20dd0dc61b880e10e0e24621aec11706b90e862a18c0682ab0e3ca488cd102a9059e0b383a08ce3010c91945f387120cdc1fa4483844e44ea1a6c389066e0fca162c3750b4e09cc385834d10d621bc47988ef10a243ac2f985c105320b143258483064646fc46a86708cef52040544197aafe065c41f88848ce74bb421c464d8e26237a30cc027002e041a2fcc15d05b9038e07380e3133517762b288c68ba70e041fa45c78282006a2b8c62f088515be35e82890d81157e23685e10d2914be0c88cca8a0712f42629184842f04bc10b44d985b60bbc3d08651000a00041658fc12a3d135e898827d2bb112e6937951486bf0d7c70a448da3de410c879916489032fcc5fa87c117b1114616c9390889f2c6c21dcb190f822bb220ec2db1e09104e80795bd29590fc686b85dc8313062472343eda35259ba1e9cbfb17fa1f045ef439986ca0d840fb435f8a0e1194457433387020e24134433186ce0d8415f43018ae253aa175c2790d423e8a16ec3b10732072c4228884858b09c4190829885371e3c8e586a908a6179c2af84d5086d09b623f96be839f13bc29741338a2205e207fc5910b1a3a32076c58309e23ffa028c00918f601446848041248a0b7caf282ad013203b4048802300da01a48b68263088618bc1a08287068d03b60288d09001231ec45684731e12010492282df01321164af28ef5055a513478780ed1e22192c0468d8d08fe04cc13282632a4603fc19883411faa0d1a099c12f03020d2407d8df51bed03b60048c7b00a23424a268f0f008202346c6847f02663c3492282df2bca22b415681811dea116423985bb1e12194404c844300da47e409780ff04ca0d2407d80ed1bed03fe7868ef51e1e16ec1ff800918f6010404e8a3704c6548c121903f01fe4eb424684f7116e391c44b916f082637da07fc00918f6163c2c1858d1d163c2c789879f24a9026615680ff1fba0264131871f148d04ce0048c7b00a2342415d86cf02663a2c020924505be203a099c00918f60aec0288d090082477478086cf011a3634456845b08e621ccad78f0880a3002463d808d014604cc78681cf1dea5af41368f11126e3c0402889bc84db002463d808d014604cc78681cf1dea4b2c7878d8d03af192c23f82d905fa249400280010ade4d4a0e7c00918f602340518133039e363209dc2db267224044848fc910363fc400085dc80a3002463d805103ae363409d8ec5014604cc786847f0326163c73f8ef525963c3c86b8502827711fc18d813b026e3c0209dc1930b1e002463d8493116e204ca1c955702763bd20ebc051001231ec0468ec504da3c040eb86731de909b60048c7b011a3b14105c8e703fb22dc409909083af002463d858f02760166894955680a33a2c0048c7b00b201440eb8d8d00ce4b0c7858ef31bee051c92141d7801231ec30681ce80a33a2c02c800918f63bd496580511e1d01660048c7b01463c340eb8ef50416363409980591d8a04dc6fb8f01027607f2105c00918f6100c7868067288a4b0c7808f0b08f2239c2c188b7116a546c40988a11bee051c10582cd1e224b1c8fe8e47000246620ebcf0d001231ec051840b250e37dc02c8d8d20fa586a028c6671d16014401e81d7001e3b141538d8c80a33a2c0048c7b1dea5af4023829b00a23634a22961b284e4b0c6fb88931e16026e2c1951a80a30024b5e80511bee4ac4326405188fe3a2c00480db00a2) (ReplayFast.packedGroup 6 0x5e42c0818b05e5097e089845f080e101412f836907820efc52889cb0af613b4b348a3e84bf097c104838d07e9097e104825f066e2a6a12fc209253e253a070c0e112e1082607089711e26263c3df811300620074012802f2aca3c4c3df82f3030207ec22f802f044a08b40bc895b132e254c12f820912d9097e08a83c113161d2c1d8825f0bf2220c2a8949b084a504435a898504f2259a179c8810456255a10ac3bb0ba508261e08fb28227044c4c989b91e25044e94f8f13039a08240898031003a4d3451490af04d1082653087b514890736089838d006200744f9411381c2284454e8a0681c33c4c070878d0f6e28144768a9d14590386070899281c7100c00e8407005e222c389915502260e1c52c40e19e261f0c4fd80e301c2283452494a30dd643241ae40e181c603844fd82f3039a082454e8a15145e1394a5186eb0e861d7cae990c913a22874511899f143e27e4512837504e61c1408b8497074e3f7a104c1cd1e26102420288ed1462294c2728fa90e0a28a451c8a57215e125c4eb85a7253e27d444f886b10de201447787690b81073678983d10812101c2028b350e22187cae981cd11da28c44ea89a314ae1394535870506ea09cc51c89ff022e0e9c43a886b214627d4319906481c703844fd8f1304120dc4179837701c623b454e8a2e81c7118420284e5293e038c3a183a9042a187c0e686be8753112454e86292b71085634e8a2913a228745118a1f0d621c1424b821514490dde8578a2f01c61bac8648a2886e33c4c3e1837086bb0ddc1ae420993f63c4c3e1820906e32924ac583a906bb0dc452081cd839a0d721d4cf1314920dde31b8a2086e316cc018801d13790bce20184070e26044c4df84c884130824179435d966a266a179c9fb1e2623b44f489c509ca28e408c8a29215e275494f837504e223fc4fa420993f607fe54e8974839b1a0431641138806101c29f89c281c33c4c3e083d1003a00bc0c080e101b60ddc48089e1140a29c40e689a5258a04247da820914020e9c0ff89c7079a15b4a08811283ff100c203815d032e146426441cd83023c4c1bb89e1140a29c41e8890101b61f04202835d138e07fc1d483ab020642544fb837114760dbc4488a01023221ac436875f111e21d4420888d294615440e683d905e61c7a1d4c1ff01b628cc7da852d14020e9c0ae819686ef060400e802f06ee222c94f810e86ef060400e802f2989044e48c811303023c4c4f08a0514e20f4448080db0f8210242038519098a29ac50083a706e2040c4d283770412065c0ae89c713fa454435a8a3b0e3e045c13c8fe086e3036c0c0801d005e27dc083836f112221ac43f89b5138e0d761e6822317fd044e7898a0513c20f4448087c10806101c26490230e42134ca5189f714761c7c1b78891075209e443588750232271c071c3cd2b6d0386070835d0a963c4c3e08aa50226038c4fb411383023c4c4f08a0514e20f4448087c10812100c203840506de22444358371133a425451d84cf0dd6528c38f83a9134224c4140838f1232044c13c887486e33c4c3e089e1140a100c2038209099e134c51d811706e1152e0c08f130f82117c22b854d146614b46fc435d81c24a7c0c08a9f154a152c1ae844990f211221aecf130f8628844f88a1d145e40641b7889109ca267c4388a1f041220041ae454b81c2060454f8aa50a9614b451886371439152e0c08a9f1c250386070929f13f5038e0c0845f08ae100c20388a881c3060478987c107a2117c22b84090806101c20280e30a96153454f8901140a27dc538836f01c2267484a8a3b099e1baca51871f075226844988281071e246413c88e50227044c08c81530446271a4d0c3a906de09c4190889f10d621b443a888d022604641ec89c703f60f345dd40e39e2600c400e89a1154a2ab485e80e293e7562c8c349a18f82100c4fb80e7099628ca071c0e313e603844d04aad9462039c4fa4aa58806132a551cdf30312341254fc45f08ae100c203854d0e26133a524ca610f862912488ca49122129c622f802f02fa29940bc4a05940a1f043dd8a70915322a42a64a6d8e32100c20384c88c5b102420187110c5a17924a7c031003a253c1354a4994da29443dd8a4894db1f143de8a6c953b100c2028637088527ee4fd8f1289cb101c20284e493871c4c26449bf9e26117c22b8403003a101c01789c30a9a1f044df888b253e1c4c52c4a9b806200741c6918694f30ef48864a658ada223a52fc84b1309297677d82d91a090d6e1ad8f3494b3041c2674a37880600740128405145758f4b2e4a17844e0242394c0250e51285620484050d66300a484c273053918ce48489010c6628a2484c62f0c5a2422506ca0d14e21ef45264a0d8f861edc52849e193c229a43e28a4c9417100c77a475d8e321d72502ca6d0f6e29a24fecf1313c21f043db949f14d920be41782fd05e235e24fdc7c1131d27ae048844493c31f043e18a48933b26943e0899c93b30d8c81844e58ad213924ebc61113a9273e3a9913e913f0dbc44f431d88c21e841c4831d0d8926f6832826893731ecc4c7471f8e3e2782498c93113b1212e425895e933700c400e943493330074133494f966a098a4a3cf4f05fa367a48cc91914b524c64e787c113ad246652c87c1141924265038a2b0f8228b2480ca6114be1f0450848ed94ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9684b86c0803b262c0ff801d004a25d200ec33b003900964c58403080a110c222807b0c7618341bf898f12ee00944af86ff005609c4190829c805700ac4c589cf0e3650543c68403080a110c312863b0c1a15c41bf876713be27944f182c5139900961bf80250b5e3c4a017c71b0ded0096015801d0fba262a00ec0e312e200c400e8025005e5594057802b06721f1419a40af9e2600ac05787770efa44fa057c02b003a115c07080b1015e117c0188407004a00bc202956513161a1440a9085131e1ec43e5820d12d204a4a71875902ce249c1d0895b0af641544bb959b11a90836070898b0056115c00e80af016242143e5899701c625c440a898f0f621a14018802f004a559438d940f062a1e244a989770e860c74ac840e180560384106870f06fa3c4c3ec898a841b00c4017801d004a55940718971063600ac2048403131e1f14789820d12d21c6c4e787f30dae1b642f2898309821bf4230420d81c625c44c783790f8a00aca71893320da3eac1ed895b12da059c4ab820d07bd053e0ea818a81c3262c0a78f1301c2083c0158409080a1f643e5837f075a0a041d980e30056117c203812902ce08dc2bd83171f4a263c4cb895b12ee0a7c4bc412980620074012802f2aca263c4cb896d025225a448194e28767038c015940f046e09640b38031003a00940179565131e265c4b681291306261437e860f12850eb6015820f003a00941d6940f012222221d6c3ad2c110a7e1bc829e875b41e40154315820a0c5218ec3ad124e42fc0948794829f038c0a78971063a25fa0a7c02b0e1e0df2070c14f01c20df619c897e81c33c4c070802b13161f644c740e1829e0df478980e10712258c0a7837d1e26038c392802b139e41e43f943898d523b121bec72506f90386015820f01c6038418b940f12e21ec41bc897712d25284494886d0e01053e015870f029e263c4bf8f1301c61f144b8414f841e053c015871b12d1053e01581b50e1e263c06d87b10df2053a1bfc0e312e10df6071802b139e244219cc0e312e200ac3de89cf132d0c763e2898e841f00ac018801d004a00bc4ab956514da5b5c4bb40e38056083c01580e30e32273c4cb831d067225fa19dc02b0806101c3ae43398056100c203875d01c50c5e07e831681c7038c4bb43178e320c5620184070a861342175d0551f75038e071802b05d60c5418b898a866b1c3c4c743178d3a00ac3a9828f0812101c35886f7130a1c5c387871b1096260c4c7896921d61fe4a0e42eb932e262c015840908060bac38b867d114a1792175c317063a25fc0ff898f01c6100c202898312ea185419a896706720bac4c2862508850ce619a896703fe263c07189830c2a23f44798853124e1e3c1bf896312a60ce44e94335862e07fc4c780e31306185437f802b066a0ef43b5838912d2254c3868a4b26010c76789802b0f72263c4c583710c6e25d218bc02b041f1f7c4c541298252083a071c95f01c6262c015833b0fbe25d431d86e081c7257c0158409080a262c14087df18120c74789898f1fae265caa187b9212e1ca44bf402b81c6262c015801d004a222404a83170c6e263a071c02b003a009444480951316100c20285710886183431283b301c61ec44c986fb2b2624bc428837d111201ec4c1943713090ede28e887a825315442a9812912f10ece015895e871308b47f24317805628da107c55712b500ae015898a82af0d941b582be829f0dcca5794e28253101c202812909d90386018801d004a00bc070402b80562212070c9712aca083c4a9402b81c2264c0a7802b0faa265a0a7c0e1132600ac36687b102ae0eec318860d08121014140814f0e8a0e2418b89851306259c17586a112920eda1c4c99300561b4c0a7848482af03841c486310c72183420484050502038c3d887e90faa265c0ab8a5b14d229545018a4d0d36249c47990bf05d642944a889ed0aa627249e58a3c82af183431c863101c20e2407187e90faa265c3d88745081210141408031003a00940178985131e260c4b6956507661a6c49388f3217e0bac3ca815712ce154c4ad93cb12f112160078a0a81c318e430680e104a225c44c98969267e263a070c6310c7218342048405050203843d88993130a263c4c1897112c61bec1bc866b0b4e5ab4395414f890a053c15d8888829f053c156848489831b64156814e890b100c00e8025080a264c015898b0db228aa230c72512be0c6c20484050da2180c0a7898514be01ec484427188121014138827312ce3ea44c2444988c6438a217c0cf09810f6604684d687630f0438a43ab88ea20b21d4c03d0821055e3da815686ff0dfc33d43a78726413a1c3c38b0e590a9608d82a486ef11b49dd437580a23b121b8c70f0fb50d763eb85dc8603128c180431587820c52015c76700550cde8c68e6882231214088414982923252179c64b0c9d097e22c9366841311c4aee4191832223620e6c4872539044e200932681c7264c015cf13039a00ac018801d004a00bc4c787bf2ac900ae07080e31316044c1c585a304120ce4863802b077e10ba104c98b022625d420294990062100c2b88998822725d44c580e101c6100c00e8025080a044c3d089ea839b07344c541c7838e38ca071c0e10412117c22b825f01c608ac2a682f28227044c4cb42f3845600bc00e822d0212115c057845f044a) (ReplayFast.packedGroup 6 0x22841d594e9038a197c36984d50b4a1122402ce8b1e1e175402e809f08f2100424a88b71172202c96b8ef70ba2394c3868df28ba3235c05981811d8613dc32485330ece0eaa229ce8b08a657e42a888050b1e1742402c2eb19451746afc8551278e0bac45b8cb1194631fc62595bf0cae1742229c55108a611d4175876488a757e474584530b1e325c2a882ea8eab02dc3aa800e88a757e42a8809f1d164f1c45b88d705d61d942ea84530ba21c346218c7f18f9114e059818108a619241d587670a66195c65345d188f210046288ec318f9140e18d87628943128424841ab8a0a11cc04e866b0cc606ac28185d09007196c93a4801801e36d2175c03905d654aa3aec85b00721d7209ac03f00c64b5c09a8809100e4764a688897119e51ba3fcc065001d1d966f18765001d1fa650d8ec48e2336649658db28507010404e935b205e019c898831122b20d8c141871101211f7e3db8b2e8fb70a141a647d980ba11e401c93c7041a591445b88b5026a225c45094f70822109c38493028fab211c61f47cb8b1e33c23dfc08d26823b3a3decd5d064b0104033913122360ba40db83251136084a3d0c0d102663baa3bec94504da06dc3be479980c6163c7a88c7f2b824ba44a28e2d036e3e749eb8e7c8f2b110402080672d5e2bec2cf936921dd1e3e277936086f70dec9a888728efb382472d93d71e8d1dde6ef81ae8ee301947b8476ba15a5ad490c476985e24d523b2c0651965196632c887a8ec7017401c96452bbe01fc8a484108ebb018c9fd88b5280e3f2414c8ffa8eab3e5c0328dbe827f00e4b2294f710fa04fa057c039015d1d0e00c937e8cab0604255865485c711d4171806f25491cb678d934b1b1d1cae74595a7116a22842c7865b0816111457d859f0b4a1e6c36486bd0bce577c60c47299fe611a232ac7670a6912de09a9644892f13dc761967f0a6619543828497096d1c962f3820c8e3f0104aae44cf808e0ab423582e124d6178425d92610d321de41d942ff8c96018c23c840127f60784a039293116e22d417f81131f9222842798ffb084e046426781ca894314ec45b4197800a065a00ec01d0941035600e80d48db7007436d4155803a055213fc01d04fd1c5e00e92388e2b007445d413d803a04f2095c01d02551c4600e894a8e1b00749b84707803a573a380c01d1c291bfe00e96a68df7007497146f9803a480235cc01d23a51ab600e8e308d53007498946a1803a4ab234dc01d0d71040600e81008cf700743aa466b803a5002327c01d109d18e600e931a8c6700749bb4631803a3fba316c01d0d5918a600e8fb088d300742344253803a094a019c01d006518963d187648a77434404f93612aee33d427785b30ece52b429d88268c3f1e6c2cf4573916a5452176c5730639065e42b90d119ea3c649b09353059e1494176819686d70c641b5801b2a45180e9b18eb88bf317e41698eb08bf31e446ec45e588e2217492d45dd80aa45b48fe85b31146225c1d445c185c21754990917d0b5f4f749704571855a023417086d50baa4ef41a081711fa915b632d96b88aaf466c8d34553855a24fa2a5cfc3250107860f093fa8a8721149a5453f85ee501a296d27d1169147693193b12a2914564a688b48223196c364811089db1d8c1d144e585ae1e6226dc4a70c35135e426942a80af00dc02b437b80ba3f24450948b21f6577a14cd01d04f254ac130837b0531134e23c840111ce4074af894132a5622dc45a88b90b4e16fc87593611142202c47a88fb09320714af0890b11a2045c62244d18ca211e420088e7252622dc268885487970f2c99044d1912e4f7c9b044cf9086233426d44c188ea22b21afc03908f24d2c02b881f06be123a242c4792be2504c473927b203a54ac2d38709117209cc40593db06f6578217cc03905f1118628293d2806b00d4717445f8b4e19d4a7a445791ce407445b88b521a2215c45082d70ca233d4abb936129ea0714204c7490e06169c60841cd839a23e2203c05d08f21004473952b2be222dc14785b327851016af894130e1217c2201c47908024c921efd05b2be10d7e44b93df25510be623c88e72c6a11e4473952b2be2504c80e88b511721c2425985a71142202c2e081c52bc223c408b837b106d0bae23c88e72be2504c80e88b511721c242d382731142202c2e085f12c725784475811705d5045600e865b013e11c41af929080af015c23f88b511723f2440580bb0172519c96c82fb05f20454527437785ca4a841bb844a87b7050c00d43cb8d8e196c74e830905c20abc360833f0ea61f3c83743b384ce099412187210ded0eb6643808d1b3102ae3bf847112c20b4c0558cb508c626021d0d0e52ae642b21bfc00918f50df6050851527050de638e9174823b06ac9e6809d0a1604720fbc59f162d049e767800f1b01047600e80d1009221640bc933b03ee0e6408e8127258a29bc083433b99f634bc6788cc086731edc3dd8b30866b4ec4b5d4329803a0f2c9ba431d803a464c9ac87aa83ff11e40ff88e6862f2c8430a8b2a862b269ca3142c585d24fe214fc8e7249e4e4214ed5151d9d0a06417812284e3219c194420f9bc636d2106c479278e07fe9cd842882cf3d9475f8dc92d2e3e62094c27d0d7d038eb058e1881c331646528c69128a30e2057c2912a5500c686d8d0880571c1c44f88030ee1)) (q (ReplayFast.packedGroup 6 0x49ac277818113611ddea7f8f0e892f3a2c12f87770ff257e424b47f99d16163c34e8479274e22dc45a88b9112e228440587d905c63d342818cae8fb340d41bb4777a9fe01bc1bbc00f1e69097e12f8dbf29fe36f212fc25f06ee58443b8437784be135c1bb8f9089af53fc7b7425f89ae11d41728c6b04bd135e7c8840300df0b7c037425f88ea1c04a7f82e519463cf43ec85910b123e5412f8f888807003c79f41af9d1606bc26b8403198234a43fc8d3088073a2c2018d911eda163c4138f2088073a2c3bb84028a5b4f447624403880620242c7852d104f3a3ca8245539bca0c14636452d8806202479b8c7f1bfa569c45a8fc91fa20ba42c795c1036e018c97496c1102a0ad4025852d104e0b7c92285ab068202643178552904f390c9eb8eec8a5b14b4ad3481580c620546488e5d2b4e48f497488b9036e3d24405851125ae4f5470548158b1e018c63f95a7041a570497488b7116a06dc0de81bf112e3f244508fd1294a09e409f8c5b189e4f5c65648098806150c7b8440388f210046d78d9529be100c40488151b3231fc6a8481585be0c6c2d58e3690133624762858f2a0a22dc403c85721a211e4200876926c233d400285212825100e6c484790b1e541445c880b116e225c20094df18fe12bc2018c268f3336243becc7f1a9a12be0258c2d095e356a26bc1af08f23a2c3be879909ae34dc6a28cc51d1e4e9a26bcd2f08f23a2c96584d71a524e9c45a8fc919824d2c9318d028f3306bc3be8e8b1a5233043cc87f99d1e569a3ccc0630b1e346c63f95a72b824ba44a28cd9116a06dc69f8ce51142581c28888e129491df6745877d096a1e643fc8fa11b9230f4af28eee8ff3163c05985e124d6060425588db10461fe49a58db28ff3372c9319373289a3bc23ccc58f08f2176cb089035215a12ac9d388b7116a22e446b8fc9101659fc3cc934b2c2230e46b2805d25ae5acc6ab479988f24e9c45c880b1966373473e805d25ae09b49748e2d036e4f5c7ce477d896a3a2c81a87552b4e22d47e4934b1b6903862c78c39191e570463f81b701c24f5c62647558f3237322c2c0b31a9a067c6ad45598efa368225ad0351edd114e42f84b4835f3a2c2ac81af08a634c478584f10b1e2014a824559835e34a4229ce8b08a61564ad388b708f210048c78f0a8a07140c00745599d16114c2c785590b0a1d543fc90351f3254142788805a55222da3fcd611193611bc2ed949709565844059818101da32623aac5850ab21d5481a8fa08eab584464e45858ab23a2c229840100f6569c45a85850eaa47cc9998f988eab569c45a84010eaa4ccc78e475588de176ca4b84ab016606040768f0a8b0b3a2c02e95a71172202c96b807b0b0a47cc7d045859f0611bc2ed9497095602cc402818101da389a2acc4531d1615642c290350eca3cd22c2ce8b0802569c45a87550b0a4ccc1758f448eab10043fc93331e8d161623c8e8b2b4e017445c880b25ae22dc46b858f080202cc2ea81810ba21d542c2876707561924949475585d6395c0cf8e048ab3156481a87651ea115662c795a7116e22d445c88971142202c2ac831b0ec640d47a84559ab4e22d445095df0eaa15647a78405807211e4a9582730809156602e95a71172202c96b85d50ab2386a3aac00f1ea11566ad388b70b1e11e420080b30ba2067c73644538eaa114caf28559100e3c5a2accf711dae11e447388b51142071445e8913116e10042ac8f0a88a71d543338e8b08a61fe4797455985e24d842ac91be88a73e347a085892bf2003c9e38ca7063622dc45a845311711d563aa8771a06a3e423aace8b0ee21d54403d611192d1d5681a87548ee31dc47b788052a92017424a88b910164b5c709480581660b942ed846f292e4484b5a84bf26291dc63b887d91ded1dc62c482eb1e751d563aa8f3e88a7225c450880b0ec506be0d78d088893195c76141af9d1611240d7846f0ee2114c4028479080201940468c910ca231fcad38c4f116e56fc7618c5a900b11e4333800f08023cdca6f879598ee4d0472244538ee206bc237844908a601940468ca68ee306bc2248e8b0f2a1dc23d7c00f1bca56fc71c479588de1e54ad388b9101622d445088b7112e163c18d80650ec63bf23cad5a700ba22e440592d708de199c0078e010cce003c23787948ee31dc423784538cce003c77b41af88923a2c22988051eda114c3d781af190120161828f171bf61ebeadf847908023c84a6f8e4a88a7114c3bbd61106fd114e33384530eee3cbc3d78c77035f4b549a081ae8eef1ddc182866708a637cc3d7c66708a61e5623c84012b7e1ebc77e47778cce3bdc229c8ad001d11262298449206a3df224bd0351e99112674584490b1e125c2e2c47508de3cfa24bce8b089216442c785811e5e176ca4b8f6f1ee60b9405985c5097e12743bb4449889211d42378f348893112423c84011d163a942ed87952bca525c64b8c9d193631bc25582e501664e9c0c088b7117a14d44d4865705e21744489876709de315435394e903ce1e3436991a2889311e42008e8b00ba112423a846f091e3d4479f88b7116a22e446b88a1101640740e292d70bda3824adf8e5b030e125a224c05d013e11e474588050bb6525c25584491ede4e9c45b88b911ae202cb3f92d71cd61c3470c444988f20b9405981811e124e9c29a88b50ece) (q (ReplayFast.packedGroup 6 0x13dc40241e78146108c3068eab00dd073e05184230c1a3a4c03741bd87f21fa457541af985a0c146a641679be60c1463b406f835e01bc684413f81a204d68039416818f16941fc87e915d9016e7458135035e01bc23c805b00c604fc60f95a7247a4ecc97488b5117206dc6718d3d1142202c28881c525ae13540638cd4827f06bc0378c191d1604d4ad388b51142016caef923d036e06bc037813f0bb6102c2c7869d02ce167c1438b1682cf11e445081c509aa577c1e5837a827f018c2c784792d8204fc60a8c0f18fe569cae092e9181a22d40db8c1d2c0e228428888e1084d04fe031858f08f2569c91e92e9116e22d445c81b7037a06fc44b8fc91142202c7e881c52bbe4b5c13c84d5027e337c68a8ccd0a22031e2bf90072c0d016e09a81af00de1a7423c84011d16031c6628c1f00ba569c45b88b51172228440581c525ae135466a81671a2e114c6a181cf19fe0c24328936128aa3b0c2778d3d19c6079c97e805a839f12bcad34167ab4e22e440588b5114222dc44b858f092e199c28140c79d1604d4ad381af00de330474581af00de04d40b381cf116a228445b84790802135c18484f30bce577c328936128aa3b0c2778c1d181e079c02d80c700aa238421544f3855e1b3c18d85db21f2190422d80be89af06bc0378167182606bc037813519f612be34e845e8797176c205869d0d9a1694143cafb162a18dc31d85a716322ad437e867521d5073e65e88b9101622d445088b70b1e11e420081cf0d9e0c2414386511d8651546078c1d03ce016c063900700aa1c94361428786121b3c33388970b1e1a7423c84012bbe140c2f390f90d8619443318ec328aa337c68a805b0f4a0e7a0e7c6670d3a003c67b845f1829059e0d7806f198206bc0378167079634ba0b3c8b711ae3a2c09a858f035e01bc0b38d2f013e196c363926b19424a9c2558767039d059e0d7806f02ce003c68c4167835e01bc09a81670e5630520b3c1af00de3a2c09a869d092e344a09ac1af1a5201be23c8e8b009604d42c7806f02ce0b7c1bf9245050e0604456845b274e086615688b5117e3f244248fd105d20cf41e88219025e47e4011806900d645b4131905f2d961b12214cc7725ae37ca17ac2f52b4d059e09a8e8b02ce01bc2c78cf11d890b2e2748ec480df04d40b384791d160b2c037808d1b220a1e9228181055a0b7c2c7804b0d9e20241a383d1050e47e409787d504310a1e0118069050e098a037d5e50636163c34e847900de111c9d388b7116a22e444b88a110160ebc6cf8763186d0ebe16f88ad23da478c184845b00aa2b345608afb08520b0c2f38add0d7e1b143688a6480df01bcad3869d06361944367858f013a11e420088b7116a22e444b93611d865154450880b09de0ebc02e92d70ec6577c6a78d5d1b3a179c42c870d08b6401c35e43af985e31fc2578c2685973a2c09a8167059611e420093a7116e0dfcb08865126c23b0ca2a83af1b063b649a08e3e875f22dc868858f05ae33d429283251b210b2e09a8e8b08f24e9c45b81670802135c32893611d86515416583af1c723b3c9a08d78875f22dc868858f19ea0b5c29283251b110b2e762840108f24e9c45b936109e613d43288ec3116a228442b90d10b1e55dc67a82d70b7e148486e800500020b3c1658429075e55fc4078882864b22fc42488bd10ce0c9226bc1351d1611e49d388b702ce199c34e84010ca23b0c26b87710aa61a7422f8c768ee322e440588b7112e003c3be44d7880211e43289293274e22dc76188b91016225c33380db09ae14b43cc845f0edf1ebc767445f880211e445b93610ca24344abb8cf505ae1dbc290845e8a5b30bc64595bf18a5135e00784ae88bf22d445088b7112e215caef94f708bd115e08c9306826b3a2c0b38457026a579409a84d72c221b6a26bc1350db6135c274852c826b04d478b46db89d23b9209ac063026a134c95d880889a713a476b413589a6325c797869d026a384a269cc7d0d3a11e42008491116e22d49b08fc909de3ff47fd81b727aa0cfc72a445782ce3a2c22b8f6d2c22135c2698dae89af325c1828e1289a7176c2fa8651215a12fcb5a846f013a11e4200876b229e1b6c234954909de4eb222bc1670d3a115c6de8f3d2bf20cfc651445782ce115c79784b1abf236ba11dc04b013a067c0688859123e4cec1cb91c1059e08ec0194457874201bc6d743a18d3a11e420083a11912115c76643a18cce003c619833f8072134a12fcd61001e39520b3c4791d16135c19f816709623df20b3c33f1d16097c26b858f016e40d47a68c7f02ce57044a28e2b036e4f5c73d433f9d16097c26b847929fe1dc42ed9611274e22d47e48fd105d21fe416f86cf055e1cf41d0833e8ff322e440588b51f92251403187772d66209c96b8c9a8ee353fc745825f09ae1dc4a7f806308f24e9c1368945116a06dc7e488a11fa2153c17485e710121ddc3fc882718fe5562413d2631bdd202615a82df2cbd1fe69ea966b08c6401c3624777a4c639023b8c063016e4ba43b880e119551dc623c93a71172202c17592d70ab1135e26b87708cab143c33184688963196c05985e124d619541d5425f84be3644a7f8db4892f569c45c880b116a228445b88970b1e01743b1803929ee577c208807f0962305a12fce8b04be163c23c84970eee3df423787010166) (ReplayFast.packedGroup 6 0x51c15184430ce1000e23c80af08ea4674211944d1d164e9c45b883b014601bc44b81e72bf202cc0c088b511ae22842c780db080209cc2c284f71d861744b3f85330e8e16cc2088001000607fc213806b29f909ce05981812bf24e9c45b88971076163c06d85850ba24c3c2d980030821097e96a8c6b03020b4c19241e788f203869d388b51f92498c76240af81b6028c23c8401084602bc03780e103ce239c2dd9471116e22d400090d1112e22840ff840d084e17a432893610cda1d2438288f883cf03840518423015e01bc81a927b194903860f380a3084602bc0378e8b206a01a4205844708f210049d388b7112e0384089c5bb081a434408940e18146108c0378e8b08f24e9c45a88a12c6a163c0708c39075e1d92070c4790146108c0378e8b274e58d420580b701c1079e0518423015e01bc745903500d2102c2238479001e079c2c793a715f622dc45a9635112e22840e785bb28e22bfc20680010dc61f742138c2d0f621f4c581826d07722c120e7c4790146108c0378e8b03ce4e9cb1a800f081630e4070c0e100c64ba465540afa06a02bc0e795d503cf49ec0078c71186613a465241cfabaa01a405790351f22003c772811789d236f2057d5d5015e40d423c811724f6003c20582a918725a64248414991ee2f9a08bc0af206a49ec23c840118c231d447385bb116e434444b840d022719448539360815f57540fd9035081601a400780af1b9230dc6c18113022d02be0d281fb206a01a42058423088e11e420080af0072052436e8b7b2a5a4074af894130a4609cc2568529275a0bcc17c414980d23b6c34e81fb022d02be63984e9195d01ae2f4845680d3028c211860d00de05248ce84751d5601ac79a80a3084618340378149233a11d422d806b015e0694024820f00d25ada0a4c0a30846183403795d500d6028c211860d00de06940fd8149039e50fc0f382f9034a50fc0f0cc6118e9073e05794ff039e052403580af03c201ac79a41e183c23b7428e8f7683c311bc04e865503c1073e0e781e780d63dba0a4c06b0146108c306806f034a0524a1f8800829301ac05184230c1a01bc7558e931e6901ae05184230c1a01bcaea806a80d3051c034406b8292028c211860d00de06940f382a3233a097c05740699f9222844398ffb1fa2153caa781b705d2179c010806900d608bc36296cb020d097e22d814708f219c415a924326de0084034806b2ac6476c14394851f9221cc7fd86cd036e488a0a4c14904be028c211860d00de06940f382a3233a02bc23c84010ca2199c0078459028e19c415a924326de0084034806b2ac6247c8ed878b050e51fca2a8ec31ac50a1e22c82868293097c05184230c1a01bc0f38eab034a02bc23c84010292124445b90d10ca24d8467a83b70a4a36245468a9325861b342ce425f8146108c306806f03ce3aac33380af04be003c6d742878f4a077c2bf425f9b364b0415e918c83cf028c211860d00de5754143825f03ce13a46378ecb0072028c211860d00de07ec268428784be028c211860d00de079c057828705390aa6615800f18d90a763338479080205240eec00f1af905260d280491af22034b3186511c72052476181dd116e0a72143c25f0146108c306806f03ce02bc23c8401092222dc14390d10cce194416b922f25263b0c296800f185230ec9068c34850f097c057869d0c1a0dea08bc479092222d445081c5203a22e440588b7112e00e4af0952b022e0a4c1ef425f815e079c30683a109d23b34638869d067d07862ed85f50ed502be05184230c1a01bc0f0825f015e467423a8f82815f097c0f080af039e32ca12fc0a30846183403795d50146108c306806f0552467423a81a504be079c0f0828705fe0c24189934b05fa207c7e48a7f255222d428f93c68613467423a820e85ff3b4442d8da0850f11d440682868553079c0f080af039e323c63a800f10b630e212fc1e703c2028c211860d00de097c8ce84751dce100c42d8dbe84bf078405781cf1949078612f81e10cce02bc05184230c1a01bc0f382ff001e32448c6935d057a0aa492e42ff83c20b2c6ca41e183c2097e05184230c1a575403741e1815e097c0f386670146108c306806f034a012420093fb03c222f443382ff061220340078c53015a38e48c6913107970b4c56542ff83f60bfa184d3fb116e215c20081e10146108c306806f034a0c246158d59233a0a8c22c82d304750c269fd88b703ce201c6c4425f815e079c05184230c1a01bc325866708f210049fd88b50a860c24406800f04be3224b1892c31e750c269fd88b51f921cb2057c0a30846183403795d503ce0c240e7860d022602bc0078f4106f63b4a057c60d039e0c240f38113015e0dec7698d870c1a0a6601c805d08f21244a0395f128260a6445a88cf2b8102be7748dc1015e3d02089c0a3084601bc0d2804908020f2c05b880d001e02b416987330cca1c0c08981e11c89044e80e85ed27f622dc12f81130b8613fc28092648797100406d80a3084601bc0fd83cb03c24fec45a8fc9116e10ac6be8ffb0eba044c0db8e3909de487a215d3fb116a3f247fa8d8c879711e49fd88b51142071445c880b116e225c1e58d7f1b3600e420784112bc254ac38494c7022e0a4c41843cba7f622d47e492270eba3b321bdc45f11cd0c260e78f0e850f100c0078e5b1d2e)))) (q (q (ReplayFast.packedGroup 6 0xc6c00180be82cf11e40628491116a3f24333804902ce06a47228de309d2356a0d4c049018a11e424888b51f92059c7458ffd1b1a57e477a40bf817e374a0b3cc5101c33a2c18d80031ffa01fe3338167001e06ba024c069208211e410684911172202c03481fb0636146400181a9038a01740259115009200dc03f827501c2357213acd5b00ba09d2024c0491ba509d629f8290838b06a4106866700d244f418d8c53001e13a461441a9841a01a40fd8519000606a40e28049009644546308d4e835311e41068069035244f423980030802124445b889721a222d432880e919ea58cc27787670a9a437c62484ab28de322a136c1a90165083603481a90166012c88a8c611b6901a61068069000624e211dc8b52259083e3068423033d08361068069205602bc16f8ed6841b0314034820d015e083cb088e7309ca13a473b82cd1ac1083e23c80c5092222d4057820d080213a432896331e164b0c6c7420d80d257940578e65041a02bc1078c7d1dae071601b805d0ca211e420088e701d20b5c45b88b5117240749cb84fd0a0213fc86888a11016169c67a81c500fa1c0c7f1420f800637e2106c0af096901a605780691ded02be0578e46840700dc2c784b6833f1a8c29540e9a3721242066c5152a29020e6f292cb1bd901a605184790846020c745806f019a080c0cf803f24f651c403480e92bf251346df40e998660194074419f800611e46eb8a631aa6023462390352412388208cc1192bf251346ab411989823132074cca505c6329a041c0c5019a080c03480831c91032e36c93b4810749140c0804b05be102c001809d08f2108c08c869d27f622dc0418e13007e032ca3895f1080e16cc0cf82af0e7a45b42e4917d069213742c580e90c1604bc32191f90889046616f804b000611e4106803f019651c4203819f09620462106cd53271a388a034c203248a033406280030a863924031818108f210046fc803f019651c403488e7280e57c4a0988b5117209d446788a12b8208348f894a4840703340628667001e36bc23c81bd007e102c00184e928a6504a0dec00309d237a20cfcdbd011a328a08ccca7252e30ca066c4791132000c0578dd0817f199c001800f1b9e13a46a440af818a13dc23c80cc815b3fec7e8854f294a0ed413c811903961b9c4214081a2da58f2034c0630a95000e8178002809300e402e847911ce54aca0995f1116a22e414987091142202c0e292f92919000e0288f091d8a01a40018081015e012423788e7017e3aac745858f04be02b205fc8e7116e40d423c8401015a36d442b865105ae4d8476184ef0476356a056c8e7116e4344211903508de47342d995771e1d012606d8479080201246bc903511ce22dc768865125263b0c3b7404988f2100447388b7117a22fc4338849206a02b46c480491d163cd49b084ef0b1e215c868865105ae4d8467a8ec3047614943de40ada06a36241bb88e7116e215c23c840118ee318c002865105ae4d841678ec309de0e5c42c8e44809301240d2918d22620f2c05640af8102000c03480a3084601bc74980af1d5611e42008d9f101a396424884f7237102be7558f4c8103000c23c8401010202bcaea8e8b017e239c4db88b7036e06e49b084ef27aa579472a40bf815e020400185c5115902be04080af034a067c7458c6114c638f2057c003010202bc81a80bf08de018c034809d08f2100487282d318c23b9c47389b7280e229c32896c703fe22dc1748ee910f6179c868855b0cde3b8c2d993f10caa19843b540bf9e7e13a4766408180c6000c0348049084640d405793f5010202fcaea82df248a57944568e8b0b560604473845b0b1e251410c8e5c817f0b2c05f40e189d238e205fc06308f2079c7558e8b274e4ba41368945116a06dc7e480bf033e1dda05fcfd105de1e84720408180c602bc9fa9035000601a404e842301020c6caea82df1d164ba44a280e108de4734872819f017e3c2c72794d30caa4bea070c4792baa3a2c9d388bd11ba22dc868806304da06dc45a894525d2163c9fa80b701b620542ac80e12306067c72240e19142153c2f38fc91fa20ba422c845b10e64f5436286d10f1a397c328876d0c2e1f1a040c0af206a018c001806908f2108c1078e8b0b1e4e9c1368945116e22d445c90d11f922284405854f010211bc8e6902b2d6616cc1698fdb0eed02060db806308463a2c974844701c206f457d8aff05161f8c5758b010406184c040420fa06a000c0348423034a083c23791cd21ca16cc1699399206a0a766308edc841f11e420081e711ce26dc45b81b7041e19449b08ec309de4f5471c420f89d2079e6308ed081c3322c9eb8c52815f028c211806f2baa04da035c65b0d9621ca001c0af000640d46f18d8f015e102c0348049084601ac16f924508860262035d035000611e420080e100d63a2c0f388e7136e22dc0db81b921a24cdc9b08e3d09de4f520f3cc611dcd01ae034806b015d038681a800300d21b6c7c8400383ce02bc0348479080201ac74593a7116e225c08980e1015e000c10741e781c202bc0018de300d23642070c0af00d2012423c842300c6079c9fa80e12baa3a2c2c793a7128a0b7c92288ad0b56060422d82191c9d0386057806908f201ac0708e8a80d7102c211806a84e7051c908936e83cf02bc20580690146108c037806b834a) (q (ReplayFast.packedGroup 6 0x175c36491890486162c2af863301f209a20f3c1e70d3107de34f84cd2496079e1698676822b03ac79a80eb03ce07fc76581151dfa1754238925905a6239c0cd82ef1bb5045679b86c70bea04546c441e781d6079c7a88f3f1da2066c001847903ee368428e8f47146a064c0ca818d1d1638247448e5a83ef0b341018e8a83cf03ac76581ff01d607dc74581e71e5e066c28e8a35041b06540c68f0b2c8237ca0f3c2b5033611e410c8da31e82079c745918d2586083404d8f48843318340fb8e8b059a1c420fec1fd274d082e55a832315d907fe0758f3501d607fc76588e7116e204c630819b08f2082c745821904c2083213ac4432c35098621184432c36366210cc19b0076540a106ce0b059a353a105cefd037a391416a81850ced07fe09b81ff1d16082c106421185aa436a106cd95008a108c033963d29560a8487680c08417082c1668d8884170b340cd956d1d61080e1ad95d083ff03ac76581f79e5e079e105819a81d7066c01e80ea839f131499641cb8d5a110c51341bd8cb611c4050850b08d106a632d86c90d79067e32a86f68337000c684416788e21b244014131897a069c89741198b0658ba089c44103d5038626791ce81bf108c02282ad2c7a4724162833c81bb17ac2938b1f0c2a2ca2062c019295102fe32b9680817313d432c40b39846023466340b1990a02346ca40af832614d2056d19f1e2501feab58d2880fb167458b406f807a060a034d5ab0ae5015e3ba87ec8093204c42b892a8027142c91a4003800601240d184732265000e81a8f0f0026000c0518479084601a402b82df00b601bc03f807d011a40ac6cd96b11aa501fe051842300d2015c02d806f0026000c23c807f2d6237e203fc0a3084601a402b805b00de239c45a88a12a763f2474588c30c1a0b7c009804b00fa49140c0902b115a3cec7a0845908b651242c0821880fb015c009806900b63a2c03e830518f901f600180131bf1016e0cd924480af199c0098003014611e42118057001e016c03796b1037a354a02bc0131dee015c051842300b601bc47388b70026199c3068e8b00d2027423c840108de01f403f8d7f26823b8c2c4936103ee13bc36e91310d5e11a203fc07d00d211bc02b805b11ce004c7458d8f26823c2c2c4825e80fb028c211819f00b701a440680131b5e015e26980138096000c0518479084604c4009807b00ae0b7c922944d011a02c40c0845b015e016c0cd8e8b00de163c9d3860d116a228479a8191023254ec10c875480b7004c02b804b05be02c422d9245030202340988003014611e421180af03363a2c037858f274e183402d819128e200046a693f5043237f202dc08d1b1211e49d388b5114218342c7804b05be02c422d92450302108ca9d82191df9015e02b80130006028c23c8423015e016cafc807d1d1601bc9d38191116a3f244508d4d0006230ca9d882708ea498c6f586fb1be101f6057801300ae3784787405b80ae04c47524057802604c405184790802108c02b806f11ce02bc45b889702260b2c23c815b00f610046c487950421015e098800308f202bc4068037059622646a6403785963622009c0c5002604c405184790802108c01b805b0c1a239c22388b7116a225c4508057022600dc745858f08f201f41018c2f00ca0ebc648407d800611e46a78065075e382a02bc8e7116e225c23c8401022600dc74588e700c622e44058003085100de922819b0091004e09880030146108c009803700b6015c3ec80de80af00dc0098131206a073c0f34037806e07ec0098131015e20340cd80b31b420be461c4037802604c40018479015e066c059803703ce226493d8c4c806f02bc0cd80b302b607ec0098131000600dc03e8ed118ea015c938835f2a2a038203ec15b00c614fc0b38f34806f07ec70482f91899004e09880a30846004c02d80371d16000c03f40379d16000c23c81a904065ac42748c6c802704c423c81fb015e02b40ad880d002602fcb588d7918ca30ba009c8e71172202c45b800308f21004031940703525ac42748c6d006e09d403e80b90582037400941a989d2310493d8de4815b07ec09880af101a02b405f8479092222dc44b92711b1102fe0018c271a9e00e426840ad901a11e403180bf280e02b444c882e815b056c0fd869d09d2015c46995151dc202b4906889524e23b3a02bc8b7112e49c402b8c6c817f000c0d484e9017d06a6001869d09d2310414c8de481af035c0bf4131841a031206fd035035102e601b806308f2100424893f903fe54ac13088b511720bec13c829702623f2440588250172210c0e580ed25260b2406f420d88de22b410680af059611e42008d8d26820846b1b8f0a841b579421180a3041a067e02d860d033e3b12106c46f115a000c10680af101a066c87282d3042209d41658c2c84eb00dc9d1421185963532107c4f10b06456ca8a420d8092028c211806f101a363416580490146108c037819b01660a720e2d00702f506be1088df08353361461c8c651aad059e9388895237602b2070c0ad112902fe2a18df0815b3f2445080ac809301447628e47018a012474580e1017e013423c8491116a3f2445b883b063601a420093451ffa059c1078f0b1b1a14ec141416786fe584478640e1800637da05fc479018a124445a8fc90092059c03d80e1018a01247458167060a) (ReplayFast.packedGroup 6 0x11e420088e70a564e4408a80e9116e22f445a85a70b721844002800121a2215c43388a106560b3c67a842707ae1d4424d8772815f021c23c819b00d20b6cae8808301b6029e20088e7030622da043c0690336021c01d8450810f379c088808700d2066c23c80a7128202bc0ca811301c313646d740af81c2021c05780a6822b066c23c829e814f066c0348479022a13640cd806908f2029c0a8c03b0839029e473819b00d20b6c45b88b510262284053800102a1060e16d8813032e029a0a8ce171aa247f41668e1a822b066c034847909b204440cd8e8b031e021c08a819b00d20b6c02284790802385c6a8936d0942386a08ac19b0d3e3a2a088c06911ce066c2d688b6815f044c6a8408380d211e4041819a810f02bc765808701c3319c03440af810e01a4a9f819a810f01a4333819b000611e404380af1bca00ec1ad8f04815f021c034819b08f2107401d8e00810f01a4333819b08f200f4007841d1af9020e16d867680d33c3c03481110106108c86782ad25ba07fc74582e1011a0c6c043819b015e06040c280e126ca3be2070d2dd03364fecb4988b71b1238dc0a88790815f01a40888083219e4b74043819b026e4d9408a40838222021c34e8571022202341568069010e066c04193050bc249ac2368357095612fc9578e8b015e4c740c996931e2d02be0cd8479026e3c5c05792b70ece079a041c111011a01a4043819b01c2045477c93f52d2601540414115810e04dc77c40e185c20234156819b26ca5a4c09b85dd0107576c98e4069810e1a742118069022204540c180e108461a7408a82ad08e201140cd80830302063c0c48e8b0a1658f4010904b03a618e20c1c423010e1a740888115011a01a40c180e11a9e5a4c7034183811a066c9b296931a99020e34e8137010504467628087033611e406ec2d51d4101a6043869d008a066c211806903060ab41708115113a06bc98285e10e7e044415680dd1c2d06be21180870d3a060c08a82ad00d201140cd81af032a58f4011805503964fd479e41af8846021c34e8183022a0234034819b035e4d9470341afad26353c0fb8d52830701a4043819b08f2080c96581af0076063c0c481951d16060c9fd9693117a244ca2096ab1afd06be10192cb1c2e021c0cd847927ea0004782872f033601a4043847927ea000478281bd1d164fec45e8913116a0154b49869d080209849db96ab035d080e034819b040606540cd803b1dae38bc0cd418383063b92101c2031be509860c18d4a8407066c01e84790306379a0fbc47927f622dc9fa80012826148c95441bd83261cba034c0870d3a066c211813700d20454a6e8e168107108c08a808d0336000c2d88083115e00ec05288111f92251c7e8411585c20ab402285d50daa3a7413381710486182c26e863e8107381c45785b080d3021c0cd8069081649ac96584ab022a3a2ca6e81370106387c9fd80ed116a38947e492c31fea355208ac069010e04dc0cd94dd2596102c0cd8479010607f470f4069810e066c034803b21aa0292034c1151d16037c0cd84011bca380c32b8a3500d2353c9618e04826f066c9fa93fb000246c208ac19b2d1e066c23c80df1bca07f470140dfad42066a043c1151e1e108c06f92cb01c2021a088d2af0515021e04382ad05c2037c2f0916d25be066c08895db04063a2a088c08701be4b7c0cd81bd026d021e06f92cb0846038415680df260a4b2c39f804525be108c170889d24d61c8425585e122da11b40cd8479022212fc08295db010e3a2c7c990b5015d044617082ad01be011496f84232596227498285e1022204de9578e8a82231cfc00181fb1efe06d404340df855a066c2118111030204dc0fb90cf01be07fc74581851dfa066c2fc81511c9d037e0fb90cf022204dc170808d033609846d18e0b01be0a2e0c78e8a84c3433c17082ad008a066c21185f90f0258f4011916d04c619f411dd07b2a3907de088813703020ab40cd81f70daa1704b2a41f7822204dc0fb82ad0336108c10181ff1d1507de15680450336108c0fb85712c7a008c0e541f79e82065470541cb855a0114654819a837b064c0c78e22826f0ab40cd8423026e433c238925b0b66072c0ff8e8b037a0614af78e44839711c492d85b30336470c745818f2bde37ca09bc19b0d96470c2b6808d26390446088819b026e22bc79b4137811a066cb508da282230ab421186cb0222433c238925b0b6604dc0fb81ff03963a2a0ffc14727b1072e031842325d2072c78541f78222433c365847124b616cc09b91c31d16066c457806308464ba40fb81cb1c0907dea6e819a826f02340cd92b91b1104460cd8137115e018c8e18e8b0d96196c97481f71e760444439823b1e8507de365865b05e904de8e18e8b011a066c09b808d033639fc6c44137ad42366a08ac1151e1e04dc7628479033607dc96e85e124d611b40ff82d51cce386a10cc18f1bf907fe0cd847903fe059c32d8e8b07f21fa410c870112de1ab42d18aed0b2236e210cc50b0a7241d40f341f79d8a066c23c81f705aa086474586772caa51046ca42198cee080e0c98f1a83ef066c23c81f703ff0b346c641f78cb649ac255846d0bc23a2c0fb931d03ce1d9c0578d8e83ef196c236926b0bc20114380849f03ee07fc32d81e703263c220ffd26b098e019c04f865b08da1784022867b0f0a))) (q (ReplayFast.packedGroup 6 0x196c02882c106a609bc094c15702520afa137c2c106a64bdc333869d053e033c06880f906da466c544826f0c022a3c54887092b8e17c214fc35325da013c195824b053e0d0a195c0830066466c4aa42f5a4e60bd4b51812d80da013c09642f5809e09a40168241020e247c97742c18cb6014419582c106c20cfc17a943b028e08bc1bbc3e929120f049bc4349a9121b0217ac2c106c20d9c1b480510656013c180834906ee1a4c135802d2c1e041c17a808f28ad0dde028832b05820da41b38361060201b41a48245038e0d0a1afca8115062a5c542874b00550d6e19f87a505d50d2632d833f009e09a4b079023052e56941a1d19b15250cfe1e683c90d810c0602782bf04d200b446542c180a20cac027830104d600b4120810705824794167432b8cb6013c97b846d24d6578c0898691097e00a430c830904d215bc81e43018602196c02782ff2172042c010802d019e09a4b518325045e08e48a8828a864b17cc1f7910302533edc09443158fea3c4c2c3848086131c6441a43018cb64bdc180903702250c060278301061201b4b51812d819e13840a1962502590c2602780511526466cace80d1020e486c81e43018cb6013ca598269005a0904b079023052e0b3cad2932302fa11341808432859f013c8cd831506120b3a18ad62506da0c2648f963e85ff47dc17f4307a53205e2066d0a90259022606680ed01123912182c02904c50bfe4d691e485f71e6c2cc87f285f311345bd42f58e3242a2179cbf717e61eec5ec42eb8d7a10b42bf42e3809e486c16742a985c20aa2167c36d25da1384219951908990b2615e80fd01210b1623d809a858316bc34942bda996548489b42a98d960c1c9bc83c106850a8eb0092ed08650a7e06880a106ae0d4c94c933b25c24bb43548692853b588c3014299807226ca08cc1192a290a5e8039569073d0a4e0ef87a50af90a463e18f12851711342194289a202160c4e042798f621672130d29925e9066e359819a822711b40898690841b0c049534203889a25ca0ffc5050dee137c21984a9097611320fbc6c90b39079e2ba843883c3168455a41cd8b1e33aa0e5c58f1b5d071e0218082837b14443c9900727d506be3f48a84835300f423f91b72bda57c20cdc301087106661b284e6832f06cc0c58954832b166432d86c9228a1e6c0d4828917c60c3a08cc8b711ae0462009c471033a004a0c7c68f031b19ec8374189808a051caf481992a6e074c9914163808620720a4c7970fd504de0e081c68227044c909411583be451a089c67b0bad044622c869081d7195439440e3a00e4de206fc6f90b4102c6924926a815f034c0688516814f1d4c3e68784810f06c4041c0a101a200ca038c7cd280501aeadd86be80d3038c79a4035809e04343f781488013129c06c40058966333a001c19b00124e4c0018005084600d48e38f0e806b066c01a800880cb16741194063862a541202ecc55031a31f2004c00518f5000e0048111000601744738e8f033646dc01e847911ce504caf788b50e123f244508fd10a9e09e416c85f080bb066c001805d1242001423c91d703c101760cd8003016e001402e82012d26058c642405d800600146308c6e8007066c0028479000601740028fc70335017601e80af010d000e0018005033603ac02e80630402320464282b900c9018e02e8005190a4fd42f580550336001402e8c850bf21dfc47388bd122630b47898065276e5364785405d8bca066a001c00300d6018c7978c610336017449084791dce475c23391b680bb199c02e40638336000c0358069032a01c423c92891d16018c10685832a2a538445a9117117101c623c819b115e020c06f91d708cd01ae0018063016e00140cd806b191201c4490820127ea058c6534071833600144648c7080d7000c0028c87016e00140cd88af00e2029c490820103ee01ac64240a78336232476240718336225445a945d0a524f1a001c0711e5e066c058806908f24a2474580710006545410640038162066c0538071000622dc4098a5d2221029e0388d99014e0b84058807124a6044c9fb8efc8227066c0538071016211e49448e8b05723be2058c071075a029a038c0a70636066c01e8829090a01c40028c7c80e3029c0cd882901be066c0538829016201c478740b1800a30b2038c19b08f2029c089808305a600140c68c550302108c73f8e8b057207449299169088e01c43048afd1e1654540cd8479080222dc45a889728ba0ea43848523095a21dc05885eb0ca5044e0cd8829000a326c0cd840108f250e440890ab102622dc9e3851b10ee4ae42568709000a0b840898c3124a602c2089c1370ca5029e0538ef48223001464340a7833611e401e80a7083a3b12053c0a700ba037e0cd8e7f05f1029e05380de815f107415440a78336001423c8c971f96020a043c00f1871017602e819b007a11e42008491282657bc80e927b116a3e6c38484050b4e228417581cd2999020e3fe852921b501a648b819a800b014476280050c1a01a4328819b05b611e4200841d11ce045407480dd000222dc45a90d110ae2284abb8cf529ea10242134005810e020c00281fb033601a406d8479014d001604180af010e04440cd8e8b030201a416d84790802001478b865108d647bc26185b327ce1604a7d4111833601a416d8eb11d163be4002c19b05b6) (q (ReplayFast.packedGroup 6 0x13c17a81b10142034490d806d038e0af42558181190652fc34382652d46078c160405d80ae1b2402892f700ba0d5c1a9906500ea007c03b82bf22da1a1c97692f5253213b40d880ff0792066a03ac0570d920174832835700a20fe497b80750662044c0cd81b101ea0414050813f282e00741cd86790dee4c640de419b87f204448cd8a85151e29ec54a87e90c2a3a42089c05100ea0cc402b86c900ba41941ab83f925ee196c1e683c5079203fc0d88c8301ea02840f494bf003a1684341819a81ff0fe4077919b150a2a3c53d8a9514fe1fa430a83211d0503be068929902f901d602e835300a2013c97b807502ae091c12882bf0106155c061827d036207bc8cd8a7f02260cb203ac0570d920174832835306ae01441fc804f25ee03fc49680ef036203d407d80a1027e486ca0b801d06da450403a81bd8b4a066e0d6817503363b8207fc6c920ca0d4c028804f0cb603fc0d88c8301ea0284953921b2c020a2a07fc6c925ee03fa0cdc5a103c22bb41918ac281ff3c4c07f819b23361694546419b9e2603fc1a9835707f2013c05080d12532486c0be836d200e078c2d09308812b506406186b32c05017602880570d920fe402e8331012a008400f942900ee1a1c81e8a67217206c42d286fb063a03b60d693091e250256028805d0662013c02b86c925ee196c04a892d01de06040d880a101a2094c90d903d006a12ac0ad80ec82eb0f8457a40ed8b42497c0768ac282b716940de863081df03bc089c39f073a1bac088c0d1060d03be76283f92b4a466c54287e91ad6317474894ef19d10256028805d02ae0cc402780570d920fe404a81ef0142034490d8253061e16947628f1301fe2bb4567831f1585025632d809f28321acc21c820d0de90176027805100ae1b241fc80db0cb6099413494b30d0e1a14016802904824bd402e83a5012a06c40b7815b0c62168492f8ec51e262bb45708ad916360f541a5958f2afd02561b083690601017697a86c925ee017404a85a501de113493584c70bae4a6432a81b123360a32077c5a50cb64a8407781b10c620462077c6ff2b4a0b3a04ac17519065894600405d8182066ca0c4057809e196c02e811300da03bc8c5805701ea09ba02bc11300da03bc8c5805d00a204441b08377028e196c5218095085a0cfc1868057050e06541ad8691215e143c3e48aef15b62cac5548a7711c62c2202bc0ef0cb6044419f8113028e01441b08377046e01b48c5805d03024bdc333859d0f621e7436083c300ae406c3878ae315b62cb45778b2f0e9e00aa02bc04f00ae034c1a4c10d09560b0202bc05724f21fb2077c65b022201740898095067e013c97b81b101a20e841a486eb06ae043414b808f2cc21164348870f062a3c3204ac65b067e01b402792f7226a57ac04a81b101de02841d082530dd64f7414b96608223044c036805d0cb6013c08880f501f609bc04841118226014432d811107620ed6166806d231644d4150806b085a5464b5143b1809e196c0898111059a01740a3806d030201448c594ab054201ac80f810d09565a8c184c1d905830c24076cec51e1603b416043af85a60c22088c04f022601b402e81b1014203440e3921b057a0ebc0d880d124e6196c97b9023052e04421d7c05d022606c405080d1009e486c03681c7057a03f404896a303c60eb62cf8289162d0c26785847b01da19dc685411380ba060432d80db00a24bdc1848361067e0cc4089835701ea041407d926b074206c41bb873f062a0eb41d78f13213a2f843b3818f27ba0ec41758afe87633c2c1078f16875f07ec3d8844d15422c0453a908115ed0eb632d833f06c20ddc11b879d0f4a16721d0c33f282e0dee1cd829682270144184865b0662013c97b82690052044ca1d43498362196c19f83490d820f0c088d4172cc21c6408843498cb61e7480387a32cc21f2408842b7856e1b0218bc6910d26117400e430980a20c24a1d4315862e2aea160c2d51a150a7e2b7830f0d81050e7858f130b0e4c2208ccf0b1e26161c57d40f1862a3c2a02ec65b25ee0b041ab8143067e017406880d301e21bdc3d186c1077a08bc1a1405d8582196c02e806d24e6050c19f968b06a60d5c027805125ee0c1c137873f0686051c04b81090956132424f835b1e160ddc23d833f046616042ce848f0f3a1fb445b88b50d821d9c44b8fc905d2046414f8d9b2592395214fc40f28ba000467e951f198509be12382510066117434a405d8286196c19f82c106a60d5c02892f704de0a7c02e80d301e21bdc11780a720261a4214fc65b08da49ac3489599014d017697b82c10cb6050c19f8357060e0144b45826f0662290c02e843115fd0176549805d130e007202ec35306ae196c34980a7025e171c8fb9017046a2edc2c08ef91a1a00f402e94d11b21029e118822f0fc2029c1a4426f8286196c19f82c106ae4bdc13780d1068509be183834282870b0432d835300a20c2414f814304de4bb48c5414386a64bb41ab804f048e5a8c12881432d4a1a5422e80cf0e2e0332184c65b25ee11b493581130d2212fc18490cd0d810a7e1608353053e033c1b682ff889a26b214fc05105820d4c14f92ed009e0bfc4c3803285ff0d4c1bd82ff0052090412582e3061e1a4c9bc8fb9076208e21bdc65b06f6033c1b6932f0c021afa1bdc09f009e486c87682e2853f) (ReplayFast.packedGroup 6 0x10b414541e381421dec32d86c925ee4a64953943a805f0bac01286c900ae014432d802f047208c484787cf04ca15bc360868f03c64282017c2eb004a1dd4364865b0f9a1f842b786c1005e08ba180c315159100be32d805700a24bdc14b90a1005e078c0c5846d2c7d0bae364805705e9009632d86c900ae0144a3586910d26117423682d306020114036809101260ac41508253048a0bac166806b060e009411b823107d20c9406a81b2804b196c36482b1054201ac18381950b020094117818100ed00963eb8024860f0cfc80f42eb84a2091402282a105621b2432d852f036a0bac18394310dd60a5c184834d0fa20ef436043098f62199c1af43078fea1fac3ce834c85d7196c36483450b3e1c543cd82ea854711344d682a286031b2432d869108da50ea17ac52f036a2a4a174c67b01610b8e3f887f50f3a455a167c0190fed05b6050865b0d1e05b4129429981424bdc14c871b031e45f4a0b42998cb6028497b8265018a1a3ca0b817f0df619ec38795b301620a2c2168293976e3c3206bd2f70cb64a6437b829701ad0a367628f0b041e363c77b81c31a1501960288331228240ccb2b81d10a220192004c09f0d1e002412942878cb61dec3ba9299052e31e20f1c09f0cf6196ca5f805725ee078c8a0802f050e0a34058844c851b1dec2268ff924d50a1e0c58b7a805f0744b2b81770a261d5c01780c4819b015c26581b30d9209bc138961722fa05fc8038079035a033478942718142196c343801d02db05b4a5f426f81424bdc32d82650e461a1c94c94be841b0c7c5b387c116d107de7898b6f092a22dc40980a91a1107beb518433228e41720f4d21b03cf05fc80382970d820e6c18740e3808a196ca9280e3018a5a8c19f837b02f5038e0bc817d2436428407141e3867e5a2a0ecd52502f20c9406240ffa00e55a41ce40779e1611ec24788b7102602a40188d0480130024380405d8aaa2e3202bc051009e015c364805d01fe0d5c1a9906500ee291c2e39599028e49ac22689ad23ca0afc0ec86850d0641bc13380290cf507660ec8235079a04420ecc1d90b3901de02b86c901fe01dc341906f02c219ea042d033213a3c4a03bc04f01fe01dc07a808506fd07860d683fb1ef502160368091048e0944042803283b31e940cfcf13020f2bd419c8af315e101de07f835306ae017402b86c900a206f403b927300da0624083859c80ef014402b86c900ba03fc1a981bd00ee067a0dec2312d2a08e203bc35306ae013c97b8e89020e008400f807702120afc8b6868725ea19547fc41078d924bdc32d8163045e041c10a80fb0ded067e0fb805683372ccc555855d162105d65418a95152e0f74542416f97922f1c3e08bc0821701b40854163a1a6077c0ec80fb06da1bdc26f808a827f363468481a91de9042e358900d0871041e26f850d08721ac42bf40ff80ba015c364837f24e6051c08580ff0d0a468481187c881ff03fc02b86c906fe40a4036805d226a042c1478107009e051c649805124e604fc8d090230746058c0adcbe30d924bdc32d815b1fae087436280790c561ea20b1c581043e08ac2ce87a5079e0ba47628f13092a2bd445e833904e104fe1bf806d00ba44d407f80570d9240a40858107028e49cc34386c925ee196c09f8be302b63f5c10e86c50c560a4c3d4415b846e0f34076413f809e324c0fd92f70cce08ac2ce813f01ee408c12983a3131a25bc4b583dd132104fe08687232632009c0cf410b81fe0a3c083804f00ba0dfc0a3865b00a249cc02b86192172042c016826b05a61a1ca5f9023015e077c117823107a216048838ec481ff017407f837e82233c4c5b780cc820f01741bf814700a2015c36482f5030203fc15896a307ea54842558107061208da083c21f085e167207fc06d231503ee287886281df125445b8813015234346098d05053232f2067c6b1082a10e2063c6b103cd01d65818b010f662c1202ec04f00ba01b403a80c7036203ec0e382470121031e06380570d9201d4832835700a20fe497b80cf0222466c0cd8a8504a21fa41c48556819f41941ab83c5079203bc8cd80cf04a22a0c53f82c30aad033e1e283c901fd031e02e806d00ea0d4c02780c7036203ec0e38247116503361e98bdd17f21edc5ed40c780ba015c364807520ca0d4c1ab927300a24bdc06380cd2336066c4aa96a3019e0b8a066d273018e466c1a9806d009e02540f7895502c6091c38b40c786a6013c05080d124360db499196a480eb014402b86c907f2013c97b865b00ea0d8406685a50e82041c0d880a1018e401c0b794bf0d0603b2063c1b12c0e06b40638e8a82671c8c94c41078b4a0fe406d810723362a3c5408a85151a2a541b7870b06a21f1439841078b4a0fe406895a5022204cc083810f200e1c640d6904702ea031c2a38ebc819b01d402880570d920fe432d83cd019a06c464180a103d252fc2d086870d060994089d02901db05d478940cd80ea0f34028804f00ae1b241fc92f7019a466c07690290b4a2a5454289af1e2503b61e283cd06c21b2433382650b4a1d04342817506bd03361e283cd07f2034407781e9021e1c4c2d080ec80eb196c027805d00da49cc02b86c905ea06040d880a101a2071c90d82bd01fa01d40ad811304a65a8c06690230e320e7cb0b9660822712ac1d7826480eb015c02e865b00a2))))) (q (q (q (ReplayFast.packedGroup 6 0x67a071c3310cb6038c34c961708da05f400c802d04d60e0c15140e3866240cc34392f502e60bb4789827f14ce041a06bc65b00420144198812907220024819806b9e2600965968b2b0f822bba010c05100ae053c0048021004a01ac80c80d701c6457411089d322f20da41e083bb00360484062817681c7015c004806b2032014401280e30366086c076961722fa07640bf40ed80ae038c0d980210d0e196c318805105a601ac0048025043624b4114818101da566407740eda96603b413786b11235038e035805100ae002401280e32c2e09948be84dd031a062c0bc822303aa05ba071c06b00a2015c0048021004a07ec333868701c6062c80c895502ea13b497a40e380421a1c02880570012009432d86312bee008434380a125ea014402b8009004a074c176805100ae0024012806b044640640f3406b8042015c071806b0d0a4f02035c0e300a2015c0048021004a196c035818103660874496823505a61a1c0fc863111be1c4c077d26b0aaa03ba11ad61704ca45f410a817e83f3014402b80090042038c03581b3014242dc32d868725ea18c446381f883c3151c0f041f98012078a035c0e300a2015c0048021004a07e4118806b032e082c132868725ea0d748168120841713741c083f507820482035c06b0a2216720fcc05100ae00240108025077e08941fa8381071a0994a5990770d0e4bd406781e7824207540f1cf130aaa0fea0c7c555151904860c58b3c81c7015c0048021024206cc05080d7031e038cb0b826522fa05fc26e81d9a00e067a071c05100ae002401080250242063c11b81b30cb61a1c07140ef81de3b120c7c0090042015c0d980a101ae0144012865b043e05a40ea94bf0d0e099426e816f9d8a3c4c2aa820b02dd048602b80090042048406b814f8142065a090c05100ae00240128239045e053c26e81212c2e45f40c6818b02fa29940cf418d950a29ec5478a97152a29f43e086e48243014402b8009004200943438121031602840ea81d325ea464c0cf414f80a2015c0048021004a08e411782650242062c0ea859c82431a1c004895525ea159c2ce402587f214bc0da8a8514f61fa401240d78d0a1a0c0c68264804b3b1462e82951d210086010805100ae002417a865b01ae06040d9821b014224b40128767281e099434786310cf602c414640258042014402b800905ea035c10d892d0366028432d86910d261164236844d004a0e1412e905103d103ae14b875f073615bc1b640d78042015c004901900a70c545648a928043014402b800905ea008402981b3043a035c84794b329060a6206bc9d90cb61a4422c80d70ba60e041bb40d7818a52cc0bf82970ebe0eec15b40538042014402b8009205a014c84782650d1e0c54564963f12aa0ba2029c65b0d22116423680532c7e062c035c17902f60854062405385ea0cfc11283f5071a3c4c18080528043014402b800905ea196c97b8021036601ac053823701ae099434780e38c62167206bc0a10e3641bc0c792990eb245f40bf40a78cb60cfc0ea81d1280615bc85086c080d7015c01081b300a2002417a865b0d221164236844d004a13741494025935a196c06294b30866009449681e6804b0744850900d26f10086028805700120bd432d8239045e00847dc856f0d821674a0590a08043015c00482f5045e08e432d869108da16740a7963e8013015c004802100da00941c782a1011e10cc09095a32206008400480570d9200941c7808f00da10ccad181212a62196c035877b0eea405c17d829720ba139c2518fb7067e59f436492f7050e062c543406b8d92196c3488693240e117482e8252804b008402280090d92015c17a8145004a440c00d86b6804b015c364800905ea00940d98229043601ac3bd877501ad009601086c900a2015c00482f525ee0094143802e804b01b432d86c928d6481c01284dd062e1fb482e879d01164952012c65b0d22117416680e3005d008600486c900a2196c010838f066204a2010c05100ae1b2400482f50cb6008411083e907de24b497680250f9e0a7a012c6c905ea0fa4110915d0cb651ac01283170236006a012c6930cb61a4423681d90049008602b86c900120bd432d92f7004206cc114821b014201ac3bd940f2532099434794be80d71b24a3587f50fe213743ce8797018a4f3a010c0570d92002417a92f70cb600843bd877514320314132868f052e01ac11a833f014e0a1c0fc819701d5029e36487750012015c3bd8a1904ca1a3c17a92f728161c041438517093e062c935963e80d7088c0bb802f83162a4a010c0570d92002417a865b28d61a44903846d00d600bc226802120ba10ca035c7f529da0b8c1d3808a805f088c0bc8025831658fa004c65b0d92015c02880250ef61dd40049273008a01b4048809305620a8426582eb059a01ac21681e3014e00bc85087cf26f1078e158908d00da011497b81b302da4f7413586f7005a12a2017c77b0d92196c053823921421f349bc4009804a196c364805700a20bac017833103c600240d980a105f208dc0b481d1297e4a9c347812906c60e0c035942905150be6198865b0d921f34a8b829e83c71f3c1f7856f057d002601782eb004a196c3648239045e1f342b786c100a2196c364815700ae4bdc14390a1031601cc004855f05f100be0128057005e078c0d9428b95fe) (ReplayFast.packedGroup 6 0xe8401740cf8bbe4bdc3468057005d033603694ab008a177c97b865b01220a8412480cd0366028402b80d5253218a4344836d107e05ac31240cd808a08bc049833f0e2e5a8a057c03505e9008612485df25ee196c94c8020814f0934346868b029201b4022803309b64bd204ac0a1003207a2049c0a1031626ea041c06d008a025c219824902565a8a01ac37f00da0114004803501060f6c12c809081070dfc01a80090bc2014432d80830d9219fc33e83f9059a04fa041c06d008a177c2f0865b14f201dc0a394ab0e6a43141da4077808a0fcc89d961c806b0dfc03680450012177c01a8259049e020c048918b148e0a94195403586fe01b402280090bbe178497b8077006a1b2433f867d2656015c0d8814700d6009c08690a90872021e358819e80d71b24049403586fe00240368077010e548c02285df0bc24bdc32d80950362051c01a868900d6420c33d9023004e0432035c37f00da01dc32d92f70012177c0439523012a06c4028918b006a1a2431a814703020bec3ba806b004e02bc97a406b808a0d2201ac37f00da01dc32d92f70012177c0439523012a06c48c58635280a596c22e80ff006a01aa04ac06d008a071c068824907420b22043c04504aa09348c5808680f33c4c0fa8071022101de1bf80090bbe178497b80770d921a0433f867d00ae1bb439d807923362554049c071033d01e6022807880ef00242f0837f025a01b402285df00ee403c39a81470296169404980950d12420c33d9023004e043a04ad5230cb6596c1b6833f228e03c2049c24d01060d0a03cc1470e6901de1bf80450012177c2f092f70e6a405c0a380770d12015c1a140778fea187c3f6405d8c0e263201ac1810cb600240288035240e0b04255805d009e486c086822902820b8a01ac04f0302196c00485df00a259840d8833f02ca486c03b82c10b3e12ac0789017006901de48790a103c9019657787df1659006600c969080bb034c432861a80af028413040538182491c04a40218562011406a96a301d60cfc0bd4009804201b4022800900ae014432d8053029e017426e8065211a01dc05381b50366033412380330d720594067819f044e513c85b80930d8a01e421681e0819f1ac43d294f0819b0084022805700a20024029805d029e01dc05381b500da019484684dd24e60244113821b04520332053c06d00ca0d64377908d09ba053c02280a7048e00cc06780d923220da421c8f1307ea1ac408340cf848e01b4032908d2c2e13740a786b9019e067c10a83bf02f5033e08581c4814f01b4032908d2c2e05c426e8045012245f4053818b04160632053c78b2be605e203bc06d00ca011432d868704a2092c00e92f5012204f4152811b02e609c431895f702a5017602b8053004249cc00480510cb60174132902900ee06040da81b3059a132c05387670d0618c414640a7808a09ac0168265056201b439180a7033e089c1fa90b702b6024a053d2f7021604d203bc04504d600b413282b1029e01dc3418071014e513c1fa9483077e05dc0c58a7d15060b0c53f40a79e26029c37d80e2814f16740d6930880ef0114135802d02e20994b0b82b100ee0fe47eb878b024101de789819f0d6a042c803817703163b140fb820d1509017602b814f00a60084036927300124bdc343868525ea01740da81b329564a6426587410e450176004802100a6015c0a7868700e24bd4342806d24e64bdc02e8253094e40a40cf85f306d2132c09980d880e301b4358862d0871017602986850d0e0084022806d24e6002402b92f7012209a401484cb20324bd4137872303160484181859d031d014e010806d008a002402b805d09ba0194846869304a2014c04881b5044e01aa032c04505620e14048405389ba0944029405d80420114004805700a2196c02e86950d264f74135845d005a01940da81b3059a029c0f440658d264f74970802e80bb0084036800900ae014403282b100e201740d9816d0e8201aa038c3f906ee17ca02ec02f048a0ac402292f70cb6028406a96a301d60cfc0bd942d08b24a64348870f1e2602c4afb852f01be0172032c2d30042011403692730012015c028809104d2090480c82f524aa0c540a68ac91f020ddc05887a5035a01da010c00901ae014402b814f00ca1a0c33d924924d64bd43b3865b004206040d981690c6224b4146402180ca0144010833100ae053c06b868325ea0024342867b20de50a4067902920663c4c03880e383162a1454a87bb153101c602b800900a2008481980d700ca1a140a786830cf641bc19892f52852033c814865b0c6216740a140658042196c0288057066204a41b180d7001201940da81b3014e24b403890248163038c5774071861e4de403887530aca15a405893cf089a5922071cb2b0f762cba032c057005e008432d8051066204a41c180d700ca116434782cf25c10196010865b00a2015c1988129071e0d8c06b8009029e18c418e8a930d8214bc032830e81af01440048021205240cc0ec805701c606cc0da80d700a200240109029066240cc0ab814f0cb603b434c961708da03bc0bf8019005a09ac17f83e281df060410f81d503a23c4c2aa843b051903b632d86870c6203b2071c0d700a2002401090292066015c0a786671e26041c80380e3031606bc0ba40e3a0520cc481980e302f650b422c80ed863a)) (q (ReplayFast.packedGroup 6 0x1ab4238909f005e26441fc949500ba25ba017c00908e2427c00f86ad013e005c03690df295600bc0ca821b224900be35d8471213e0fd406a401f803e005c0368045001211c497b865b00e200bc3c0877f0ef2446437b83f9004e00a4a5583f506ee19f4342826b20f6171c0d380cc805f01c400f801700da196c01783f90d9229e403b402f80e2005c036804500124bdc0178167233e177c12a91a9142e4afa017c017008a01b4004913d00e2007c939859308e200c46109069295640b41fa948906d20ddc1e083bf010a274c85b80910842023c16982510c3200ba047c9dd1e163c4c0cd87b31321021603694ab07ea0f0481681e2806301c400f801700da0114004847125ee196c28485072352186c34c8691205a00c44e98537290e0242018c009002e01c403685090a0e186c816801f0cb652ac1fa836909ce0efc238869905a6231c166913d24e6151c0188d41010a3d2a018c03107f501c600f80090b2601c404f808f0efe02bc00b8009011e1e0497b87790dee01c40148027008a031c33e868504d6099c1c181312119033625e8108818f261c03840ad941e3c4a047c071011e1b244c3408f80e20024238865b015a1a6434882d3019a3c4ca4a809d08ca031c00b92730012164c509810b0d6254c4047822f034e00ba066c071002e02b4014804502c209a2063c01f019e0022056c0710bbe1ce48444071802e00242c9847125ee196c88c94bf0a12141c30d81670d2201c406385a3022602b40cf40c7801211c432d801700da4bdc88c94bf0a12141c30d869902ce46a4022859329561d040638251003a0a9404840c78012059c391853701ad02b623885090a0e186c34c82d30756011493990650e8256f4134836306c20af401740858352371a018c5871a5636c48db8f30805f3c2c2aa849508f622dc01888131a0a2a8c054401f802e002423892f70cb61b2c17091c3213e0334154919f2232500c2d196c3141202b200bc0d9001200bc35680c7003e00a400b802725ee196c042906901f607fc2ef816706660fe435d83f481b30024017808501b21b242fd40d9801200bc35680d921e6080a06cc0c7001200bc356896f0fd2021400f8029004e164c97b865b03fe03ec1ce83310e72080c06c91fa81ab1ab42cb897b12de264414886c9240d0216004802f0d5a007c01392f70f020212063c009005e1ab400f802708e24bdc92d909f0bbe02163bc81fe805f002497b80c7001200bc04283f9019b11c432d86cb05c2496c53c919f0bbe0fdc15580cc810b002497b8085018f1b240b385df018d02160048085005e4bdc06791a921e6168c226811880a701cc02940cf8b2611c46108701015f477c4ac896f0fd25682042c00908e24bdc32d82e124b6427c8cf82a90bbe1de488c87ab0e724274056402f805e02bc04280090cb611c492d816725ee033c3bc91190d0a0c2c04f80d394f20a7a067c009015e059c017902d08e2496c81980cf0dde1bac879830b089a034c1fa8369077e139c21994b30e422c145508b0316022bdc57c87b30771033e057865b001211c4348925b02ce00bc819808525ee46a40678c2125ba069c00f9077089a15342e9843306d24112067d1a920f641dc610402f815e0214004859302ce07ec01787812092033a017c02f06c2002405781670e8211c492d8331010a07ec2c9866701b21bac87983a3089a035206cc0090b264bdc8d480cf18423ed4ab78a1312ca25744b783211dc1035e7898555089d00be05780850012164c32d847124b6059c0fd92f701ae09440ab902901b2119428391a92326446427390f30e4600bc22685372976438206cc593073a199c610898d12d625bc1ee89911e261a14a0180b081af02bc04280090b260e740b381fb0cce033c3c090f3089a034c3a080d595ba2bac58183dd1601034e377836506aa139ca598432819f002497b866723521ce4610898d12d625bc1ee89870d0a2642042c0090cb611c492d816725ee1a640439119002e00a4133833128060212066d2f7070246a461080170609031e8d48987184102be2ef85e100124bdc8d4844d001225cc610407980f20a7204bc06d135a495404b40a7828a006ca919254812b0cfc3d2857e8127137c2868579297e15dc00f80c6810f4194814826480f316449b185871d6501ae83290bb04c9015e0d68b16806b1354244402f8662055c15f8fb704fa1b12010cb2b165e1ecc596401997ee2fd43db8bd8801340d497b80510012177c1bf804500da00d401080190d9219fc33e80570366062c01794ab00d60fd41e08b3c80d7177c036802f29560d6497b867f00ae06cc33e86810d92196c0358079037a08bc0b1859c805f19fc33e86c9005d01e604780872a6101ae0228263005201aa017c3f90b4a01e200cc0090bbe0dfc0228021006a01b4028865b003241ec53c807729560fd40178227045a01142ef8021012649540539522805f01b402285df20f61784001809104925a8c06a81b30316065c265807b02562a0454a8a7315122a2c1b980e4803300241bf803500a200640574021a02e01b431a8090803301b402285df25ee196c16694ab06b203340a280190366086c11480a100ae11643468095011e07bc3144019819a0514022806d00320924047809308660554252802101b1006606685df00da52ac1ac92f70cb6033ca91801924aa) (q (ReplayFast.packedGroup 6 0xcec05485831a6634a416b80d28153038416d81fb08f602a4001847b0b02160c7aa848d02a2383a070c2db03f611ec07080a989260fc445b80070151034e2cd80d281c3511416d847b0b02160c07080d309b236e2069c047087a11ac20d84bb1246173c879933d2c52511403682e7107a276c0699011086e41747d280cc81e3517c3b3914c815300ec4098183015103be4c4936081db1274a2b40d38dee453c3cb867b01a61fc2075d05d284a043a073c09d2b5a13ac856824d0255039623795e3205609548ff40df850a120a06cc047087a107c8ff8255158d035e23f91d680bb398402e8ac681ab01b48239191019b18a4b1640c788fe1362059c04700da10f4912933d29cd02c616d9646815f000429f40a78de20a3c17b82db027616cc32085e70246243448a88131046408204cc04b269e07c40dd8aa8810b0bdc0914077808210fc48e406b80063d5a012d11b18d64d74a93805d03e5008623685cb2c75006e23695e3011e5a7200ac06b002a021403b401580ee005465087b100d6006c2ce40158012161c00c87b104f20054012802080331ec45fa809900321ecc8168bf2810b021413c401580ee11b43d880092b7a403cb6187410e72104ca53841906ca0d8c37780150896139c197843881331ec45fb842521260262012c425004900663d880190133037c24040858a7a49aa03bc0771e1501e603c85a1162d01d62d1807480fb22f445a89131162026203bc02f0f62168c035407587f2031a038c43f1f9d01ae2c38b16806311f406e402f9e1600bc3d8800900621eb421290932afa015c0ed91bd286611145f68bef0f822f5a018d5fb0061015e3d6957d03b64daa018c0310012015a032c7b100f9015e77e858708f6084481a8d30806300bc02b80091dfa00c41ff847108f6161c01780b700124b4c03280b305c200e441988b7116a225c20885b30d2a587c324963319c90196017808d0012321401e84710f62123c86d88b711720b4c44b880b0f22221c15c83a90f0216cc03592a3019a02c202bc0091d8a015c2608d3080af023423d8587190a000c24788b7102647d4b2a96871e0d00c60048ede805f1ec400b402786262b4200fc2fd2915005e789837f008a007c00b8027028e00c43bc8781034e599c37b861b04862304139853d20a60ccc0de402780ae005c018837f004e0024849802f211e520c28c81fb015e14f42a0822515262cac56d8ae316422c2455486fd06e60574073834e80af005c018801f00120c4c34580a700e900c600b837f004e0024018402f8012005c849837f0162009e013802f056a3fa494f8070805f426403b4027808a17543458b3513de4194076401f85c2005c01385d51d3a007c46093bd211e069c02785c72ccd007e00b802705c21754004802f003e3c4a017c2af22960fac1f2882104820c641a0401f804e0b842ea8009002e424c042801e804f015c01780271e2500be17085e124d612ec460402785c2009c032802f2875019600b802705c2206c032943a804f005c17080092126009c05840a78ef241240ce850b10c1015e02b8f12805f0ab4053802e80eb2b4456382c315c501961f283eb01ad015e00b805700120dc4018d0930061015e00b800921260b8400f8027a13247844f7401f835a1674179401ba4c249aa00bcf130012005c2ea805708e21a44800846300ca03945968b2f0f661ed459587e7162d005e02b826d00ae11c400b85e11e3e49aa00bc01700ae11c406a807501ca1934004801b003e1094013407588e2118c28485070c361a4200dc01701aa00242128057205a03ac169801b00ea036200dc9d908e201b402294ab07ea0da40778091044e08b400d85490ff6246a077c255048a1a440e4832f29e101d6226807481d7276400484710d26596c34b85cd2022197c0728379087201b4a1d40e58a8a08ac2a640d581020b8400b86930b9a0f941f582c70012035422680a787ca01b405391f881ab4bb406a80ea802f005c78940d99dc203646dc91b71a6503667a98d1d2a22037200fc003003d005e01280090cce419406f80d9201e005a06cc00901be0394832866701b103b68b594aa81af0ab406b40318b3a02ba00bc031088e005a075c435285e0d02072d00f20524194022806d04d20ff439c874108721bbc0cc40e385ee2b4206fc7ad0f4e0d84375873a81b3113400b40d7814e22ca06ac24905563e9cae4825b025619ca067cf251eaa064470740cd818208940574009801203260018f00818f1fa45ec40af962e2cac3dc8b2e815b141413b4087a01e021a04cc487053502561e483368127011404c408f882e0322045c0b11e25021694f8fe905660992040c44315fd015e2ce805680ef011483289ef29660e4c0484071a96652aa02ec0670182491c04f804506ca047c38b8245116500c6832844320524064901402f808a020200fcd271dc20b5400f402b9d8a0b546834027888601d200fcd271e5a41647b1401796062b5c5828aeb0e8a1edc0154009801224dc1bf40098012007c356802f0efe52542c987790f02009c04f850508e24bdc32d86f709be4c5c29e80930af2005c40b80ac802f196c00f801700da002401787790f024bdc37b84df0a0a11c43568027262e14f404980950af2022c02292552d3e0242017c009003e1ab404f8593005e00c4892846121960792018c009003e) (ReplayFast.packedGroup 6 0x3c4417b93fb0ac257c405e88b705a616cc0db881327ba1a4ca1c857b0f9e14c2053c017000a00240a392c3014e02b60188db6814f3a242cc80a705ee4fec29f80bd1bb622dc00081b705a6204c0528181041208cc47495350b664f74aba8692814f3a2477e8595007a51cc45b88132caa0292019c0031a3e000c0028009002e4b0c6d3847f01ba04f2002c0051dba001406d801719f63b849618d7d01de00cc06c80a680674b0c6be8033014f075c76f403381de4b0c34e8d7d1bce3b2c13d8108800b036c00b8005014e34bc07b8f85087a01b421984e32212179c05692c301b21e7cab0807b2a6600cc6ab80b11b9900ce0238f8305ee279c01996a3024a1d0a053cd09002e4b0c0638db9002e036c00280c72586029c06c91090bce35446db80b188fa00ec4ca40a780064b0c6d3407b8bfa469492a962c800b3c3c06d80172586001469982db00f638340af8da480f7046c6dc4005802e001406d807b1a264b0c69485050f3e330423f80e100da333cb588d2d087e0fb421a84e30bfa4694b25407b802e001403d80a725863662053c47f258602d203dc2db2586570c7e68819120e01ec28280a70f3e031c0368599258636cc21f83ed126e10d42718db70bfa03c2053c003224602c203dc141004210fc49b8daf014e3dc2002c0db000a3cd4a608d2e800b005c96180051a66000c0a18f39000601ecae1811f105610fc0908db8823f570c04cc0c71b65018e00180c71b4d001600b85990a32036c2658477258603240318d13000a026428881d527d25394a23843f0f3e15ec3ad84e32a6246942fe85f7220649541b6914d0dee1cdc38d839481331664002851103aa48342bd87830f1a124408f88b7117a225c4899271127a3532002c5190366062c0028b8280c7146496182db0292026416d83ff1f9a20644088813120e22dc0318f10829348340d9818b2285036e06d8ec4827304e469041439a4e36b408d8f2c81b7036c78941399b5245ec26c40db9e1e342400b80db028e0324b16828f2586363437880d91e21036e0a180170b3215440a380db03f601ec53b8139162d050e00b85991d124b0c58b8d091e1e391c6c68ef5126a035c7864141ab863db208ac599008240ec0a381a508b208e4118879f07de5a7c45940d98b3210f406c89ad028e49540568114827f011c21e93e51245036649b879b00da166421e962d086626b4a0f84e32205005e01c9035002d00860018f54802f00e4004801700360084070404980063492010c01700720124004801b000600847ae40498072005c93980ef0092000c0049273112603747b0404988f6000c004927301b2124c45b8049027b000c78340218b361dfc01092610bc249da055cd29223a333a00bc0171a11026ea2c8cce81031dfc2cd81a728861c9c8af40179d8a005c04080ab0006026c79240ab80ce10fc455409b8072005c004806f1f7e224a040c0171f7e020200bc0390136005c770859b1d96002409e847b0155005e01c809b0012005c6cc8135820e3cda00bc039002e04d209ec0ab027711fc6e241359b623dec23f8134802f00e423d8017026b166c055409b9d8a00e4004809b1b62041c7bc409b807204d409d847b1c02026c797413b801236647978f3705ee12e40c48e52826f041c6d7413588f604ce7e59646820f0bdc245865705aa0124492881f020d04c63228ef6825b000c7948f27013637fa094c4fb2b8904768eb8eda8227000c67c41099db624dc76f403980723b12077c0031da903a623d8108809b000c0388ed48073013401c8ef481a733c46cc40b589b2366204bc0452d46025a04ccd9902be380203ac23f0ee500e601c8f0e809716240894039801e03bc785812900ea13a404c804b08f6003c1ff80d3187600e432880e90922504c27e88b70956359c86880b481a711ec1ff859b01a600e42489413116e12ac3c7942081a7003c61840758252003c0778f0b227a034c08e8d770b1201d208ec0d3025203bc0208f0b08f6003c1ff812d2b62000c45a81311b4e046449b811d0ca258c46ad411da27a068c08e967b02a60d841cc8737071659cc93491410fd904c6ad888b721a24cdc6d9412da27a35ba069cf0b01de003c094913d2a4e034a095d337198904a62748f0b001e330423d80b08243029c7c3411f9a8a5ac466c411b807a0a9a08cc2b50409044e19a9504820f00047f840ef9e1e013408380ef1e5d043e6788d9681df3c2c278847b01dd043603b89371b45041e083800f09d236ba085c4e91b510426b4d92e8820f590c78540ff80063442077d51501de22da07bc0031eb1033603680f701fa033207dd0e526f642b2073c07328a2315ca78921a8153160c2c48eb6809b3c3c78580ff06fe02a402680e7227a3a2c001858901f5039e89e8e8b2b621624237825e809b02a407f8f0b075a0134914902b01ce11ec0018989161e03642498b17116e087c554855b26c103fe1bf80e5015103ee6788da681b3160c7aa40d3826e07c455440a981a603841bf80a901660eb2069c00301520dfc785847b01a63a2c2c483f100024ba46c58e8b2b6222dc16d847b0b120fc400395d100063c0c06c95b1116e204c23d858907e2215c01d800305b61944a7c892b0b6647bc70840d9808e14ea069c2db06fe01b421e92f1245a0362054cf0b06fe034c05480e18006347a069d4450152)))) (q (q (ReplayFast.packedGroup 6 0x3ce16c8058811f10f47d7808f29a501662c7805881c7038c1ba40f186fe10f4036843309c6442402382ad25e203c42d485db2a661814131836302a6040c383845d275503c621e806d0866137c023950f07660994081815881c7038c18d866700730dfcb14803881cb073469440e386fe10f4036843309c6442418d8667008e0b5c91291ff27ca43bc78a950f01e6261c1298ac681bf10f4036843309be442404e8faf29a61c7431184cd221603f4080824d21c903760e58d6e81b713a46d94027804e349a06cd57719ea1c0c3b4966d047a1aaca8440d7a9b60b42068c58f0b1236ea050c47d0a7e0004a09406185ee54f4001847d07fe4fec29f91ab2b9a22f40008061122657c4a09893d0b7e16dca8484992441013e28580a103420344027933b243623148da967b06d9031e0048eae818b194c43d86a70d4a1d342d39266817b3dc49438e1a8043195c17e8020815b2fc492840738a0a11c404f84690cba24b40398c57039e02b421c40b988fe11ec09340a787fe029c9fd40b580a233ea058c18504ad02be0048f6e815b141426f856b0d421e042a240ab81523e2a00ec01d01ea0a9407c80fa803b007435490e5020a42b201cc6dd00721ec4017407980123b72032c0650071018e7e481c100f2018a053d2ab11690266249807b1169025e05c82dc80f73f2417e92d1266501e62b1947480d7000c035406f801234ba035c0091eb101a60048eac80c713c4b32405780123c3a017c01500f100ae03387db01be0242013c6cd0071001600b8005288a0322002cec51b1a005c064802b24e6005c21e8047000a1b7436f80272c5a0514884861d00f6578c20f845907da1e7c823402b802e032407280091e1e031c68440278c4e442200cc0451071005e7628ef5002e44f4002802b00324b0c0078009005e1b4c013402f80ae00660158017003201c40174019802e001400a859b005644f400c87830dba1dfc65e8471227a0bbc24888b7116a215c44b8fc92916002c0008411282616cc25585452c2e34c41698fea803344f40048019197900be89e80e0805700f4017800f00063efc96180091126005c89e802b1e09015e00780091f7e019c02283d92c7900be01e802f0386015c03880030c4236aa02bc02f002e001400a86dd05aa00f42ca85611e0a11ec7bc404388f604ea017c02f0006010c49b8d8a80870024021802f807a002401740439e1e570c6d9402f88fe107478740279a6634c432b82f11a5600868e595ff1065005e00b8021101a019c020809d000a40d4a5592c10dba553c0f582b5028a44c43178027248e193a013c2a50189008600b90351b1a00662748f0e802f0064010801700063efc793401780323efc01080192586001401380171a26000c79482c51bfd009e01080ff0032008416692c32a2209d4096402180324b0c0078009004259340378d2880430064007800925860084a798027291e019c923941922b24632013c0192586003c004802129e6001401380170da600bc0558d412a1a334a017cd3f2bea3362013c0192586003c004802129e6110cb0d948e804300647df80050006006400780092586224c01080170da6383c00184b32a3637742c68f628043006413a92c3001e002444980dd00064a1c70840198032344c00c8d990042006409a40218032366400c8009018e3cd200cc0191a52008400c80268043008401e80030032002449b8da9054e3d7a010c0190042009e09b8f70804300640048f6d2b863dba00cc0190042009c00487831132333a013c0210032330423f889909d2335a010c01903864a1c6a840199a1200640048fcb1209006600c81470086046406440199e1e3c34ae18d08802f019c02181472a9d005637180090dc100167628005002a49cc00b4005802e0024002802f25860c4c6c680e31e210056077801700324b0c0028015258601aa00cc033002e002405b80031eb60bdc0048026802f3c3c00c8017227a00143d8878701ca2cb43b680208033005c00c846b019201b421e92252bc64eac0a2808f0866411c35d80968033001400c8057000a1ec43c38b2c80af1db476b4019802e001403487670eda0064a228080803300143d8806300ae0264961859d059a006204cc003027102066d780c71a51018e220806280d300143d8878705ae2f2a031c2b50bb6579c323929f1116480a02bc58d0041005e0028017227a1ec43c38be51659005e00b8edd002e3b2c00b8cfb1bc6015c6be405d800635ea02bc00301ae3b547cf8108802f3c3c02e8d1300060b6c02e8005018e005c3d88d9725860b3479480572bf63caa02ec05d1bc613a4660405d9bc60174038806280bb570c6f18098802f01746cc4005800a005c07280c8802f001400b9035227a3dcc3c38f852a262cb200bc005206a005a019c0031b4d005e019801725863632019c033000a44f400b811528a6132c5844033802e001489e811509962c242748068800b005c00280331a6600249618db91dc2041c7c340339d8a00140048081003600ca040c017000a002496180a70102344c3c18d3127f622dc44b80ad28de504c0578cb6815b12ac9ce968881034b0c7448d130f0634c49fd88b7112e02041ff8ce1089234a2053c017000a002405392c3016202b4a3988b710263cdc17b853f1bb6000416980a50302082409840b1a586363401e859908fe) (q (ReplayFast.packedGroup 6 0x19401786dd22361c7c89880c326ba110c359805308720d9415884e70032025437786f3070e0e4c3c48ea280570dfc18d8005006e00961bf831b000a11cc012800700d200ac2c480d2806f0a24040402b86fe0c6c031401f801e016400e8ec5003e0dfc0368007011a00ac01b82890b3e25f492282df23f20604561812f091e22fc424805b00d217bc334820e80d3001c798405b9b363cec9798e9a806f0dfc046802b003e001c922805b2baa060424888b5006e001c6c480891e1500de6cd8f3b129a3952015c00708f611fc6ce401f800e306c765400f80a200ac03d8037001e0dfc035808300d2163c042806d126e10fc21a85e70f96007c6db408580061f2c6d3406980d6020c028802b00f600dc007837f010a01b449b843f086a179c6d78f7105ae01a2042c0030215020e0358051005601ec01b800f180a03bc6be837f087e01b421a85e70c1a0424a8288bd12260bf4091406b80a200fe035837e806f0dfc0028007007e00dc0418067010a3a2c001808b008201dc9ae9341223639449b481b7030e469404890e9025e454a045c00700060dfc6888937087e346c75a847d2a0a179cafe4085807e020c1bf8005006e15440038cf70f7e01dc71c8ec909ee100423c962681070dfc0028037000e020c042808b00da10fc21a85e719e2007c086408586fe01c401a408386fe001401b800700063b240368937087e10d476985e72a0a22f4489828080f7014403d800f0056020c042800f1d8a036cb4c90e8810b00ac028807b001e3b5c08b837f000a0212041c08306fe00143b08085810a13a406e408b8006001c087407b80a200ac045800700f60dfc0338005007e00dc24a88bf109200749ae934122364da40db8019025e26ac109408b80560144030803f06fe001401b8080810b5a6424a408386fe00147404081800e034a03dc37f00c70014031406f86fe01c474580070006033a011c2ad004645b413185d90c5e08ea02bc2df01264912024c0071de900fe0038f2e806f001c887402b80ae00dc024807b0056003c1bf82cb03ba00cc49b82d71b660274239866b0c92400c8598907007e22f424a858103563542015c09d08e619ac282837f00820164036806f010259e463592d5223644c4061936900564ca434d86af00320e4cb42808a8103001c6cc407b809200740078cc109d233ea024cc1b06fe0234660803706fe038449b8d2d08fe015c00e80e119d216eca3896b10922000445b88b5112e3f2420693a90956332c0278cdc806f015c0288037009101e60038f36806f00dc0078ec509d2363201bc00706fe0a0c01b406f89d20182034c47d05ee021448a891310d2208c45e8327040e4d5a031c0071d3101860038eca80b3000c0038f2480930dfc02480711a6201440248057003a003c9fd88b721a20184031812b05ee54f402c406388fa33fc65d96b100c63322030cce700c232e2024c051000e01240018cf91a22003c0308cbe80c74fec45a8fc9116e225c23e80590b7651c4a9e840d00020bdc25593a9009e336a02cc06119fd015e1bf913d1a11011e12095812c9e548a01ac00701fd00766898007803a015c003401d86fe0324a22837f01920164002801d0166011c0318069006a36ba034c37f00b2001400e8d6e80c70dfc064800700f20074660404786fe03240038059000a01e4059801d197635a40798d7e803b0dfc0238059000a001c03c806f016601a4031801d08fe07f40574079a21217fc036843d086602742378faf29a60de40768655208e557c041406f800e0074037406980b20dfc0028007003a01a2031c00700b2007403c404780c6007605b837f00b2001403d801d0146023c0598047006a0202023c08f06fe016400280b3008e016476b4047803a03cc03d401d800e023c1bf91090bfe01b421e8433008e342404e846f1f5e534c2f180ed06f219541be80d5003a0334075408f80b2000c2748ed480f70dfc02c806b800a3a2a031c06b000d017e046803280b30dfc79980c8800f000c003403980ce03040f6901522b22b1418840079e020dfc09f8006806b0b6c02c400d916a3f2445b8857102611f432b82fd00f60f1c05d800b0002003402f82d12332025a003c0070191006e001837f289a347a003c01b01ea001c01c80f501c6006c7b7801b01ea038c75680f501c6006c7c18007003600d423e8ec72ba100d601a801b80360dfa01ac0f506fe037c07291090bce001c0718d471a02007e23e95fd2a09001e1bf80f501c6001c00f92731d6d007e1bf9273003e001c1bf808d01e2010c07a80e31f1602ac6df81c10926553462f401f81f2001e078837f01ea038c0318007003e49cc760401f86fe0234939819300da10f46e68f9d006a10ca003c37f24e6001c1bf808d01e2010c07a80e31aea3aec0548098800f0dfc939806306fe0234078804301ea038c00f8dc3274e4fbc45a80072665007e1bf808d00864e9c9f788b500023f2400f406386fe023c69880f106fe023c07a968d011a010c0318ced013232e2031c0f106fe023c0468cbd2c3222d40318d2a81e33c4407b80f908fa0dfc04680f501c649cc0788dbf05a6195c17e954d28c103e61bf808f1a5103de1bf80f501c649cc75680f506fe03c416980e3011e1ffc1bf92731a5d03d61bf843d00da011c0028fe7240a44d48ff8367221240447d395a92a1d) (ReplayFast.packedGroup 5 0x4fec45b88b5102601a41bf805900da52ac007800706fe005c17082ad01460114959802d00262a8c052894d0076374a00fc00f06fe001c00b80090ae20ab400f4003800e3cbc28285970006001c1bf801700da00a48fc401b86fe0084007903500360074675800f206a0dfc004857105c20ab428c8027003e01fc04d9504803b003c81a801c80370dfc00d8021800a003c81a8cea80370dfc00d800f289a34a4675837f00da47e40108029828a00a200dc01b001d0086007903506fe01b40158d33004234aa014c37f23f2003c17082ad008a576ca5592b3008e00b4014925507ca077c19e8329127500ae1bf91f9001e0b8415680b700121b5c1a0834707ce0daa013c6d72769009600780092225008e00480788023031c0074003801e11c40038003015a3c92007cf0f06fe003c038804900060dfc6f180111b4d003e011800f0092570c1bf8de3002236ca011c00f00920dfc6f18011105235f2008c00f08fe1364007847f06fe00440288071023a00660288060802303bc007882900b1003e003837f001e00640128023000a00dc013802f006624dc21f807700863c2c32882d700560344ad894f9116e434467a8703002204346e083ff28a9004645b885721a233d417880110ed201f427884fb09f201d2015c0071ada35c41ff85ee804f00dc007802306fe00140128019004e00cc49b80771b2a0dfc03b8937008610fc21185190c1a00ac78585892b6222dc45e90d110ae244c17894fb002233d406c807d0b7e16dc094402b80560dfa019c03706fe01646f18032804f00dc011802500320dfc0208027126e01dc6c34027803200940118037007e003c003812701720dfc32880271bc60172020c019004a008c01b803f001e001c09380b906fe192c0138de31af900de017800f004600fc31e8f0a805f008c762402b80ee35ba013c00706fe35e403b902f2a4e3b246f284551c71008e00c802500460dfc02087e500bd008e0128019001e009c0118e8b0b1207041bf88ad08e602342cf8aa7005607c2011c02506fe22b4239924505be006402082bb001e5754065805700461e1c2ce9243044e547419e86cf0c6e55f4088402b86fe22b423982df0b5601ba013c00f1e15009600c837f003a378c001802500e232fa012c37f00a20014001800f0032009403881131d1656c497481c1009622fc02a8d251092490c10b8026804b000c1bf80711a450066007837f0032378c0288f0b00d600946d9806b001e00640288f0b06fe378c01280511e1616246788eda804b56c445b90d10b7655dc0748d7c803f001c6c9837e8033003c003837f003e0c6c002801d004a0a242cf802b00ce))) (q (ReplayFast.packedGroup 4 0x3c0048eaf001e0b841bf82ad000600f4036847f295651ccaf888b70b661e4484682648017003c00480010279000e00790350005001e00780010045000e00780091a620006000810706fe000c028804c8003003c1ba903506fe000c3068071000200d2001c0510006041c7624003809200340098003000e000632b82f707fe11fc007866727f6028429f88b7117a000443d89132be2126438480c4800f012400680130006014476d4003800611fc9fd88b7117a22d442b89131f92001c17b80a10a7e4d5c0058001037254d42da85bd0cae029c05f82d10932506c3a686e8800f000c9fd88b51f9222dc42b805108fe001c32b82fd014e0f1ca4584ef0372002c00082d128260e5ca2988591c75004e006804900a2000c0fd847f016e003c0048d2d01ca4fec45e8913062602d417b853f15a22b3c00080150fc654d4569860f2cd90036028800306fe0114007800d1a5a0b94aa98edb27f622d47e493570372392a006c00f206a012400193fb116a3f2445b885700a202dc00780090cce0c4c05a82f70a7e4d5c568800b000206e40df80152a6a1ec43bf85bd15aa195c06b40039d16006c001800d27f5000e001803d001e001c1bf801705c20ab401380090ae2011423f80b7010e0804af885b304ce0ff4a5885268007001c00f80031e5e) (q (ReplayFast.packedGroup 3 0xdfc02495f91a610006005800d007a1884000400d8016000c1bf95f91a11001e04f837f008a00140078009000e00e4073400b800200c400e40018032014423e8001026602d2000c01900a200041bf95f91af9001e1bf8045013e003c004807301cd000e6c68001800e000c0e180030002003c004800d000e3aa47b8800b001a001c0098003000211fc007800928e622dc058889728ba12ac0278e4e802751cc45b80030002003c0048813043250e2006c00b001e0024000837f000e00340028e84801b0dfc0368001001e00240068013001e000c0008009017900361bf806d0002003c004800d0027576c757400d8002) (ReplayFast.packedGroup 1 0x10016000c0248007001e00241bf808d000a00f40128edf2c261252003c00301920dfc0468006800b0dfc00280108017000400780090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38090 : (runProg 6 (evenMask 217) (s38090,get4 s38090 0) p38090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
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
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h30 h36 h38 h44 h56 h72 h82 h85 h94 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6505 u30 30) u44 44) u94 94) u108 108)
  have u89 := (R (R (R (R Z6506 u30 30) u44 44) u94 94) u108 108)
  have u59 := (R (R (R (R Z6507 u30 30) u44 44) u94 94) u108 108)
  have u123 := (R (R (R (R Z6508 u30 30) u44 44) u94 94) u108 108)
  have u40 := (R (R (R (R (R Z7705 u30 30) u44 44) u94 94) u104 104) u108 108)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s38090 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3337,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z781,Z4504,Z781,Z781⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5857 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2639,(R (R Z7250 u44 44) u108 108),Z2639,Z2639⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3591,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z971 91),(R (R Z4755 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1969 37),(R (R Z6835 u30 30) u94 94),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2792,(R (R Z7427 u44 44) u108 108),Z2792,Z2792⟩⟩,⟨⟨Z500,Z3810,Z500,Z500⟩,⟨Z1180,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1180,Z1180⟩,⟨(R u37 Z2296 37),Z6979,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2950 57),(R (R (R (R Z7698 u30 30) u44 44) u94 94) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z671,(R (R Z4026 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1421 91),Z5159,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2435,Z7113,Z2435,Z2435⟩,⟨Z3201,(R (R Z7829 u44 44) u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3385,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z809,(R Z4564 u36 36),Z809,Z809⟩,⟨Z1763,Z6728,Z1763,Z1763⟩,⟨Z2676,Z7280,Z2676,Z2676⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3642,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u82 Z1018 82),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u121 Z2100 121),Z6869,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2824,Z7450,Z2824,Z2824⟩⟩,⟨⟨(R u91 Z548 91),Z3840,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1206,(R (R (R Z4890 u8 8) u56 56) u72 72),Z1206,Z1206⟩,⟨Z2335,Z7003,Z2335,Z2335⟩,⟨(R u121 Z2982 121),(R (R Z7728 u30 30) u94 94),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z704,Z4088,Z704,Z704⟩,⟨(R (R Z1496 u89 89) u94 94),(R Z5188 u56 56),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R Z2485 u104 104),Z7134,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3251,Z7849,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3460,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z4652,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1860,Z6752,Z1860,Z1860⟩,⟨Z2696,Z7340,Z2696,Z2696⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3707,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u21 Z1043 21),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z2160,(R (R Z6894 u44 44) u108 108),Z2160,Z2160⟩,⟨(R Z2856 u103 103),Z7486,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z592,Z3879,Z592,Z592⟩,⟨(R Z1250 u72 72),Z5073,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2371,Z7030,Z2371,Z2371⟩,⟨(R (R Z3103 u108 108) u123 123),Z7757,(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨Z733,Z4182,Z733,Z733⟩,⟨(R u91 Z1586 91),Z5457,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2563 u18 18),Z7161,(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3277⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3531,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u82 Z929 82),(R Z4716 u56 56),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u101 Z1899 101),(R (R Z6786 u44 44) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2738 101),(R (R Z7363 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z471,Z3757,Z471,Z471⟩,⟨(R u82 Z1134 82),(R (R Z4842 u8 8) u72 72),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z2211,(R (R Z6925 u44 44) u108 108),Z2211,Z2211⟩,⟨(R Z2910 u104 104),(R (R Z7672 u44 44) u108 108),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z630,(R (R Z3990 u8 8) u72 72),Z630,Z630⟩,⟨(R u91 Z1379 91),Z5101,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2404,Z7062,Z2404,Z2404⟩,⟨(R u121 Z3149 121),Z7789,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z761,Z4380,Z761,Z761⟩,⟨Z1631,(R Z5747 u56 56),Z1631,Z1631⟩,⟨(R u82 Z2586 82),Z7198,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3352,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z789,Z4526,Z789,Z789⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5870 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2645 u123 123),Z7254,(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨Z181,Z3613,Z181,Z181⟩,⟨(R u91 Z980 91),(R (R Z4759 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1973 37),Z6842,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2796,(R (R Z7435 u30 30) u94 94),Z2796,Z2796⟩⟩,⟨⟨Z507,Z3817,Z507,Z507⟩,⟨Z1184,(R (R (R Z4872 u8 8) u56 56) u72 72),Z1184,Z1184⟩,⟨(R u101 Z2310 101),(R (R (R (R Z6985 u30 30) u44 44) u94 94) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2954 57),(R (R (R (R Z7712 u30 30) u44 44) u94 94) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z676,(R (R (R Z4035 u8 8) u56 56) u72 72),Z676,Z676⟩,⟨(R u91 Z1425 91),Z5171,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u40 Z2444 40),(R (R Z7118 u30 30) u94 94),(R u40 Z2444 40),(R u40 Z2444 40)⟩,⟨(R Z3209 u94 94),Z7833,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3415,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z816,(R (R Z4576 u36 36) u56 56),Z816,Z816⟩,⟨(R Z1788 u36 36),Z6732,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2681,Z7286,Z2681,Z2681⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3661,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1025,(R (R (R Z4780 u8 8) u56 56) u72 72),Z1025,Z1025⟩,⟨Z2112,Z6874,Z2112,Z2112⟩,⟨(R Z2831 u56 56),(R (R Z7469 u44 44) u108 108),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3859,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4895 u8 8) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2342,(R (R Z7016 u44 44) u108 108),Z2342,Z2342⟩,⟨(R (R Z3073 u44 44) u59 59),Z7736,(R (R Z3073 u44 44) u59 59),(R (R Z3073 u44 44) u59 59)⟩⟩,⟨⟨Z712,Z4128,Z712,Z712⟩,⟨(R u27 Z1558 27),Z5192,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2516 121),Z7139,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3475,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z913 82),Z4664,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R Z1868 u108 108),Z6759,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2700,(R (R Z7347 u30 30) u94 94),Z2700,Z2700⟩⟩,⟨⟨Z406,Z3716,Z406,Z406⟩,⟨(R u21 Z1055 21),(R (R Z4810 u8 8) u72 72),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R Z2164 u108 108),Z6905,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2887,Z7643,Z2887,Z2887⟩⟩,⟨⟨Z603,Z3883,Z603,Z603⟩,⟨Z1307,Z5083,Z1307,Z1307⟩,⟨Z2378,Z7037,Z2378,Z2378⟩,⟨(R u57 Z3111 57),Z7761,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z742,Z4248,Z742,Z742⟩,⟨(R u91 Z1596 91),Z5492,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u82 Z2571 82),Z7167,(R u82 Z2571 82),(R u82 Z2571 82)⟩,(R Z3288 u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3551,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u82 Z933 82),Z4724,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R (R u101 Z1904 101) u103 103),Z6790,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2762,(R (R Z7379 u44 44) u108 108),Z2762,Z2762⟩⟩,⟨⟨Z480,Z3764,Z480,Z480⟩,⟨Z1148,(R (R Z4848 u8 8) u72 72),Z1148,Z1148⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z6935 u30 30) u94 94),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7676,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z648,(R (R Z4000 u8 8) u72 72),Z648,Z648⟩,⟨(R u91 Z1388 91),Z5113,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2414,Z7070,Z2414,Z2414⟩,⟨Z3160,Z7796,Z3160,Z3160⟩⟩,⟨⟨Z766,(R Z4408 u56 56),Z766,Z766⟩,⟨Z1642,(R (R Z5779 u36 36) u56 56),Z1642,Z1642⟩,⟨Z2597,Z7232,Z2597,Z2597⟩,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3372,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z798 u8 8),(R Z4540 u56 56),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6716,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2651,Z7263,Z2651,Z2651⟩⟩,⟨⟨(R Z188 u72 72),Z3619,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z995,(R (R Z4763 u8 8) u72 72),Z995,Z995⟩,⟨(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),Z6846,(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56)⟩,⟨Z2800,(R (R Z7440 u30 30) u94 94),Z2800,Z2800⟩⟩,⟨⟨Z511,Z3823,Z511,Z511⟩,⟨(R Z1196 u85 85),(R (R Z4880 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z2317 101),Z6992,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2974 121),(R (R (R (R Z7716 u30 30) u44 44) u94 94) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z684,(R (R Z4042 u8 8) u72 72),Z684,Z684⟩,⟨(R u91 Z1429 91),Z5176,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u40 Z2455 40),(R (R Z7124 u30 30) u94 94),(R u40 Z2455 40),(R u40 Z2455 40)⟩,⟨(R Z3232 u59 59),Z7837,(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3433,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z825 u72 72),(R Z4608 u56 56),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1801,(R (R Z6741 u44 44) u108 108),Z1801,Z1801⟩,⟨Z2686,Z7297,Z2686,Z2686⟩⟩,⟨⟨(R Z296 u72 72),Z3668,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u82 Z1029 82),(R (R Z4787 u8 8) u72 72),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z2134,Z6879,Z2134,Z2134⟩,⟨Z2837,(R (R Z7473 u44 44) u108 108),Z2837,Z2837⟩⟩,⟨⟨Z567,Z3863,Z567,Z567⟩,⟨Z1232,(R (R Z4901 u8 8) u72 72),Z1232,Z1232⟩,⟨(R Z2351 u38 38),(R (R Z7020 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R (R Z3077 u44 44) u59 59),(R (R Z7749 u44 44) u108 108),(R (R Z3077 u44 44) u59 59),(R (R Z3077 u44 44) u59 59)⟩⟩,⟨⟨(R Z721 u94 94),Z4154,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u27 Z1565 27),(R Z5317 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2537,(R (R Z7153 u44 44) u108 108),Z2537,Z2537⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3512,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z920 82),Z4672,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u37 Z1880 37),(R (R Z6768 u30 30) u94 94),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7353,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u65 Z437 65),Z3722,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R (R Z4822 u8 8) u56 56) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2168,Z6911,Z2168,Z2168⟩,⟨Z2894,Z7649,Z2894,Z2894⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z3974 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R Z1331 u18 18) u25 25),Z5090,(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨Z2382,(R (R Z7046 u44 44) u108 108),Z2382,Z2382⟩,⟨(R u57 Z3124 57),Z7766,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z752,(R Z4276 u36 36),Z752,Z752⟩,⟨Z1606,Z5674,Z1606,Z1606⟩,⟨Z2578,(R (R Z7177 u30 30) u94 94),Z2578,Z2578⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3569,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z941 27),Z4732,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1939 101),Z6823,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7383,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z488,Z3783,Z488,Z488⟩,⟨(R u21 Z1152 21),(R (R Z4856 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z2278 37),Z6943,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2939 121),Z7683,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z656,(R (R Z4008 u8 8) u72 72),Z656,Z656⟩,⟨(R u27 Z1397 27),Z5137,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2421,Z7076,Z2421,Z2421⟩,⟨(R Z3180 u30 30),(R (R Z7821 u44 44) u108 108),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z772,(R Z4432 u36 36),Z772,Z772⟩,⟨Z1652,(R (R Z5785 u36 36) u56 56),Z1652,Z1652⟩,⟨(R Z2616 u59 59),Z7236,(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z803 u8 8),Z4550,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1759,(R (R Z6724 u44 44) u108 108),Z1759,Z1759⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7275 u44 44) u108 108),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R Z192 u72 72),Z3635,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1011 u18 18),(R (R Z4767 u8 8) u72 72),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u57 Z2070 57),(R (R Z6864 u44 44) u108 108),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2804,(R (R Z7446 u44 44) u108 108),Z2804,Z2804⟩⟩,⟨⟨(R u27 Z531 27),Z3833,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1200 u85 85),(R (R Z4886 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2329,Z6998,Z2329,Z2329⟩,⟨(R u121 Z2978 121),(R (R Z7720 u30 30) u94 94),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z698,Z4052,Z698,Z698⟩,⟨(R (R Z1470 u25 25) u30 30),Z5182,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨Z2471,(R (R Z7130 u44 44) u108 108),Z2471,Z2471⟩,⟨Z3240,Z7843,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3441,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z829 u72 72),(R Z4636 u56 56),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1817 u103 103),Z6745,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2691,Z7333,Z2691,Z2691⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3691,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1033,(R (R Z4794 u8 8) u72 72),Z1033,Z1033⟩,⟨(R Z2141 u44 44),Z6886,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2847,Z7478,Z2847,Z2847⟩⟩,⟨⟨(R Z587 u44 44),Z3873,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1242,Z5066,Z1242,Z1242⟩,⟨Z2361,Z7025,Z2361,Z2361⟩,⟨(R (R Z3099 u108 108) u123 123),(R (R Z7753 u44 44) u108 108),(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨Z726,Z4172,Z726,Z726⟩,⟨(R u27 Z1572 27),(R Z5404 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2552,(R (R Z7157 u44 44) u108 108),Z2552,Z2552⟩,Z3270⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3521,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u82 Z924 82),Z4700,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u101 Z1891 101),Z6776,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7358,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R Z455 u89 89),Z3746,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u21 Z1105 21),(R (R Z4831 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2188,Z6915,Z2188,Z2188⟩,⟨Z2903,(R (R Z7668 u44 44) u108 108),Z2903,Z2903⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z3982 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R (R Z1356 u89 89) u94 94),Z5096,(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,⟨Z2394,Z7056,Z2394,Z2394⟩,⟨(R u121 Z3138 121),(R (R Z7779 u44 44) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z757,Z4308,Z757,Z757⟩,⟨(R Z1627 u30 30),(R Z5734 u56 56),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u82 Z2582 82),Z7186,(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3301⟩⟩,⟨⟨⟨Z139,Z3575,Z139,Z139⟩,⟨(R u27 Z954 27),(R (R Z4751 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u40 (R u37 Z1959 37) 40),(R (R Z6830 u30 30) u94 94),(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,⟨Z2784,Z7387,Z2784,Z2784⟩⟩,⟨⟨Z495,Z3789,Z495,Z495⟩,⟨(R u21 Z1160 21),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z2287 37),Z6973,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2946,(R (R Z7693 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z666,(R (R Z4020 u8 8) u72 72),Z666,Z666⟩,⟨(R u27 Z1401 27),(R Z5152 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2430 u103 103),Z7108,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3192,(R (R Z7825 u44 44) u108 108),Z3192,Z3192⟩⟩,⟨⟨Z776,(R Z4476 u36 36),Z776,Z776⟩,⟨(R Z1656 u94 94),Z5850,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2626,(R (R Z7242 u30 30) u94 94),Z2626,Z2626⟩,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z783,Z4508,Z783,Z783⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5863 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2641 u123 123),Z7251,(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3593,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z973 91),(R (R Z4756 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1970 37),(R (R Z6836 u30 30) u94 94),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2793,Z7430,Z2793,Z2793⟩⟩,⟨⟨Z501,Z3811,Z501,Z501⟩,⟨Z1181,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1181,Z1181⟩,⟨Z2299,Z6980,Z2299,Z2299⟩,⟨(R u57 Z2951 57),(R (R Z7699 u30 30) u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z672,(R (R Z4028 u8 8) u72 72),Z672,Z672⟩,⟨(R u91 Z1422 91),(R Z5161 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u40 Z2437 40),Z7114,(R u40 Z2437 40),(R u40 Z2437 40)⟩,⟨(R Z3206 u94 94),(R (R Z7830 u44 44) u108 108),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3390,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z810,(R Z4568 u36 36),Z810,Z810⟩,⟨Z1765,Z6729,Z1765,Z1765⟩,⟨Z2677,Z7281,Z2677,Z2677⟩⟩,⟨⟨Z247,Z3644,Z247,Z247⟩,⟨(R u82 Z1019 82),(R (R Z4775 u8 8) u72 72),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u121 Z2102 121),Z6870,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2827 u56 56),Z7451,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3841,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1212,(R (R Z4892 u8 8) u72 72),Z1212,Z1212⟩,⟨Z2336,Z7004,Z2336,Z2336⟩,⟨Z2998,(R (R Z7730 u30 30) u94 94),Z2998,Z2998⟩⟩,⟨⟨Z706,(R Z4108 u56 56),Z706,Z706⟩,⟨(R (R (R Z1498 u85 85) u89 89) u94 94),(R Z5189 u56 56),(R (R (R Z1498 u85 85) u89 89) u94 94),(R (R (R Z1498 u85 85) u89 89) u94 94)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7135,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z4658 u56 56),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z6753 u30 30) u94 94),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2697,Z7341,Z2697,Z2697⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3708,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u21 Z1044 21),(R (R Z4806 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2161,Z6895,Z2161,Z2161⟩,⟨(R Z2857 u103 103),(R (R Z7634 u30 30) u94 94),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z593,Z3880,Z593,Z593⟩,⟨(R Z1251 u72 72),(R Z5078 u36 36),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2374,Z7031,Z2374,Z2374⟩,⟨Z3105,Z7758,Z3105,Z3105⟩⟩,⟨⟨Z735,Z4184,Z735,Z735⟩,⟨(R u91 Z1590 91),(R Z5468 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2565 u18 18),Z7164,(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3280⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3545,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u82 Z930 82),(R Z4718 u56 56),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R u101 Z1901 101),Z6787,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2740 101),Z7364,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z472,Z3760,Z472,Z472⟩,⟨Z1137,(R (R (R Z4845 u8 8) u56 56) u72 72),Z1137,Z1137⟩,⟨Z2214,Z6928,Z2214,Z2214⟩,⟨(R Z2911 u104 104),Z7673,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z3992 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1380 91),(R Z5105 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2406,Z7063,Z2406,Z2406⟩,⟨(R u121 Z3150 121),Z7790,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z763,Z4400,Z763,Z763⟩,⟨(R Z1632 u30 30),(R Z5748 u56 56),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R u82 Z2587 82),Z7199,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3353,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z790,Z4528,Z790,Z790⟩,⟨Z1712,(R Z5871 u56 56),Z1712,Z1712⟩,⟨(R Z2646 u123 123),Z7255,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z182,Z3614,Z182,Z182⟩,⟨(R u91 Z982 91),(R (R Z4760 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1974 37),Z6843,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2797,(R (R (R (R Z7437 u30 30) u44 44) u94 94) u108 108),Z2797,Z2797⟩⟩,⟨⟨Z508,Z3818,Z508,Z508⟩,⟨Z1193,(R (R Z4874 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u101 Z2311 101),(R (R Z6986 u30 30) u94 94),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2955 57),(R (R (R (R Z7713 u30 30) u44 44) u94 94) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z678,(R (R (R Z4036 u8 8) u56 56) u72 72),Z678,Z678⟩,⟨(R u91 Z1426 91),Z5172,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2445,(R (R Z7119 u30 30) u94 94),Z2445,Z2445⟩,⟨(R Z3210 u94 94),Z7834,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z819,(R Z4580 u36 36),Z819,Z819⟩,⟨Z1791,Z6736,Z1791,Z1791⟩,⟨Z2683,Z7287,Z2683,Z2683⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3663,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u82 Z1026 82),(R (R Z4781 u8 8) u72 72),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z2117,Z6875,Z2117,Z2117⟩,⟨Z2833,(R (R Z7470 u44 44) u108 108),Z2833,Z2833⟩⟩,⟨⟨(R u91 Z558 91),Z3860,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R (R Z4898 u8 8) u56 56) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2345,(R (R Z7017 u44 44) u108 108),Z2345,Z2345⟩,⟨(R Z3074 u59 59),Z7739,(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z715,Z4136,Z715,Z715⟩,⟨(R u27 Z1559 27),Z5199,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2519 121),Z7143,(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3508,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z914 82),Z4666,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6760,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u37 Z2703 37),(R (R Z7349 u30 30) u94 94),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u1 Z411 1),Z3718,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4812 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z2165 u108 108),(R (R Z6906 u30 30) u94 94),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z2889,(R (R Z7645 u44 44) u108 108),Z2889,Z2889⟩⟩,⟨⟨Z605,Z3885,Z605,Z605⟩,⟨(R (R (R Z1328 u18 18) u25 25) u30 30),(R Z5084 u56 56),(R (R (R Z1328 u18 18) u25 25) u30 30),(R (R (R Z1328 u18 18) u25 25) u30 30)⟩,⟨Z2379,Z7041,Z2379,Z2379⟩,⟨(R u57 Z3112 57),Z7762,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z747,Z4252,Z747,Z747⟩,⟨(R u91 Z1597 91),(R Z5504 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2573,Z7168,Z2573,Z2573⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3563,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z934 82),Z4726,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u101 Z1936 101),Z6792,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2771,(R (R Z7380 u44 44) u108 108),Z2771,Z2771⟩⟩,⟨⟨Z481,Z3775,Z481,Z481⟩,⟨(R u21 Z1149 21),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z6939 u44 44) u108 108),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R u121 Z2931 121),Z7679,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z650,(R (R Z4002 u8 8) u72 72),Z650,Z650⟩,⟨(R u91 Z1390 91),Z5131,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2415,(R (R Z7071 u30 30) u94 94),Z2415,Z2415⟩,⟨Z3166,(R (R Z7818 u44 44) u108 108),Z3166,Z3166⟩⟩,⟨⟨Z768,Z4412,Z768,Z768⟩,⟨Z1649,(R Z5780 u36 36),Z1649,Z1649⟩,⟨Z2600,Z7233,Z2600,Z2600⟩,Z3311⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3373,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z799 u8 8),Z4542,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1737 u38 38),(R (R Z6720 u30 30) u94 94),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2656,(R (R Z7272 u44 44) u108 108),Z2656,Z2656⟩⟩,⟨⟨(R Z189 u72 72),Z3620,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1006,(R (R (R Z4764 u8 8) u56 56) u72 72),Z1006,Z1006⟩,⟨(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),Z6851,(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56)⟩,⟨Z2801,(R (R Z7441 u30 30) u94 94),Z2801,Z2801⟩⟩,⟨⟨Z512,Z3824,Z512,Z512⟩,⟨(R Z1197 u85 85),(R (R Z4882 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2320 101),(R (R Z6994 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2975 121),(R (R (R (R Z7717 u30 30) u44 44) u94 94) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z686,(R (R Z4044 u8 8) u72 72),Z686,Z686⟩,⟨(R u91 Z1430 91),Z5177,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2458 u44 44),(R (R Z7125 u30 30) u94 94),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨(R Z3233 u59 59),Z7838,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3436,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z826,Z4612,Z826,Z826⟩,⟨(R Z1813 u103 103),Z6742,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2687,(R (R Z7300 u44 44) u108 108),Z2687,Z2687⟩⟩,⟨⟨(R Z297 u72 72),Z3670,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u82 Z1030 82),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z2135,Z6881,Z2135,Z2135⟩,⟨Z2839,Z7474,Z2839,Z2839⟩⟩,⟨⟨Z570,Z3864,Z570,Z570⟩,⟨Z1234,(R (R Z4902 u8 8) u72 72),Z1234,Z1234⟩,⟨(R Z2353 u38 38),(R (R Z7021 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3089,(R (R Z7750 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R Z722 u94 94),Z4156,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u27 Z1566 27),(R Z5353 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2541,(R (R Z7154 u44 44) u108 108),Z2541,Z2541⟩,Z3265⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3515,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z921 82),(R Z4680 u56 56),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u37 Z1885 37),Z6769,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2712 37),(R (R Z7355 u44 44) u108 108),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u65 Z441 65),Z3724,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1095,(R (R Z4823 u8 8) u72 72),Z1095,Z1095⟩,⟨(R Z2169 u108 108),Z6912,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨Z2896,Z7650,Z2896,Z2896⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z3976 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u82 Z1347 82),(R Z5092 u36 36),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2388,Z7047,Z2388,Z2388⟩,⟨(R u121 Z3132 121),Z7768,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z753,Z4280,Z753,Z753⟩,⟨Z1614,Z5675,Z1614,Z1614⟩,⟨Z2579,Z7178,Z2579,Z2579⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3570,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z945 27),(R (R Z4733 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1940 101),Z6825,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2778 u38 38),Z7384,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z489,Z3784,Z489,Z489⟩,⟨Z1154,(R (R Z4857 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u37 Z2281 37),Z6944,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2940 121),(R (R Z7688 u30 30) u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z657,(R (R (R Z4010 u8 8) u36 36) u72 72),Z657,Z657⟩,⟨(R u27 Z1398 27),(R Z5148 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2424,Z7078,Z2424,Z2424⟩,⟨(R Z3181 u30 30),(R (R Z7822 u44 44) u108 108),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z773,Z4436,Z773,Z773⟩,⟨(R Z1653 u94 94),(R Z5847 u56 56),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2618 u59 59),(R (R Z7238 u30 30) u94 94),(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z804,Z4552,Z804,Z804⟩,⟨Z1760,Z6725,Z1760,Z1760⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z7276 u44 44) u108 108),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R Z193 u72 72),Z3637,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1013 u18 18),(R (R Z4768 u8 8) u72 72),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u57 Z2076 57),(R (R Z6866 u44 44) u108 108),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2805,Z7447,Z2805,Z2805⟩⟩,⟨⟨(R u91 Z541 91),Z3835,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1201,(R (R Z4887 u8 8) u72 72),Z1201,Z1201⟩,⟨Z2330,Z6999,Z2330,Z2330⟩,⟨(R u121 Z2979 121),(R (R Z7721 u30 30) u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z699,Z4072,Z699,Z699⟩,⟨Z1489,(R Z5183 u56 56),Z1489,Z1489⟩,⟨Z2477,Z7131,Z2477,Z2477⟩,⟨Z3245,Z7845,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3443,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z830,Z4640,Z830,Z830⟩,⟨Z1847,Z6747,Z1847,Z1847⟩,⟨Z2692,(R (R Z7336 u44 44) u108 108),Z2692,Z2692⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3692,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1034,(R (R (R Z4795 u8 8) u56 56) u72 72),Z1034,Z1034⟩,⟨Z2148,Z6889,Z2148,Z2148⟩,⟨Z2850,Z7480,Z2850,Z2850⟩⟩,⟨⟨(R Z588 u44 44),Z3874,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1245,Z5067,Z1245,Z1245⟩,⟨Z2366,Z7026,Z2366,Z2366⟩,⟨(R Z3100 u123 123),Z7754,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z728,(R Z4174 u56 56),Z728,Z728⟩,⟨(R u91 Z1580 91),(R Z5408 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2553,Z7158,Z2553,Z2553⟩,Z3271⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3522,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u82 Z925 82),Z4704,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u101 Z1892 101),Z6777,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2729 101),Z7359,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z459,Z3749,Z459,Z459⟩,⟨Z1111,(R (R (R Z4834 u8 8) u56 56) u72 72),Z1111,Z1111⟩,⟨(R (R Z2193 u44 44) u59 59),Z6920,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R Z2906 u104 104),(R (R Z7669 u44 44) u108 108),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z618,(R (R Z3984 u8 8) u72 72),Z618,Z618⟩,⟨(R u27 Z1363 27),(R Z5098 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2395,(R (R Z7057 u30 30) u94 94),Z2395,Z2395⟩,⟨(R u121 Z3142 121),(R (R Z7780 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z758,(R Z4354 u56 56),Z758,Z758⟩,⟨(R Z1628 u30 30),Z5735,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u82 Z2583 82),(R (R Z7191 u30 30) u94 94),(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3303⟩⟩,⟨⟨⟨Z141,Z3577,Z141,Z141⟩,⟨(R u91 Z964 91),(R (R Z4752 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u40 (R u37 Z1960 37) 40),(R (R (R (R Z6832 u30 30) u44 44) u94 94) u108 108),(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,⟨Z2788,Z7392,Z2788,Z2788⟩⟩,⟨⟨Z497,Z3791,Z497,Z497⟩,⟨(R u21 Z1162 21),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z2290 37),(R (R Z6975 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2947 57),(R (R Z7694 u30 30) u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z668,(R (R Z4022 u8 8) u72 72),Z668,Z668⟩,⟨(R u27 Z1402 27),(R (R Z5153 u36 36) u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2432 u103 103),Z7109,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3195,(R (R Z7826 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z777,Z4478,Z777,Z777⟩,⟨Z1657,Z5851,Z1657,Z1657⟩,⟨Z2627,(R (R Z7244 u30 30) u94 94),Z2627,Z2627⟩,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3341,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z784,Z4510,Z784,Z784⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5865 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2642 u123 123),Z7252,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨Z175,Z3595,Z175,Z175⟩,⟨(R u91 Z977 91),(R (R Z4757 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1971 37),(R (R Z6837 u30 30) u94 94),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2794,Z7432,Z2794,Z2794⟩⟩,⟨⟨Z504,Z3813,Z504,Z504⟩,⟨Z1182,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1182,Z1182⟩,⟨(R u101 Z2304 101),(R (R Z6982 u30 30) u94 94),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2952 57),(R (R Z7700 u30 30) u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z673,(R (R Z4032 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1423 91),Z5162,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2439,Z7115,Z2439,Z2439⟩,⟨(R Z3207 u94 94),(R (R Z7831 u44 44) u108 108),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3401,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z813,(R Z4572 u36 36),Z813,Z813⟩,⟨(R Z1786 u36 36),Z6730,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2679,Z7283,Z2679,Z2679⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3645,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1021,(R (R Z4776 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u121 Z2106 121),Z6871,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2829 u56 56),(R (R Z7454 u44 44) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3854,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4893 u8 8) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2339,Z7007,Z2339,Z2339⟩,⟨Z3052,(R (R Z7734 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z708,Z4112,Z708,Z708⟩,⟨Z1553,Z5190,Z1553,Z1553⟩,⟨(R (R Z2487 u104 104) u108 108),Z7136,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3257⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3465,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z910 82),(R Z4660 u56 56),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z6757 u44 44) u108 108),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2698,(R (R Z7343 u30 30) u94 94),Z2698,Z2698⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3712,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u21 Z1049 21),(R (R Z4808 u8 8) u72 72),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨Z2162,Z6897,Z2162,Z2162⟩,⟨(R Z2858 u103 103),(R (R (R (R Z7636 u30 30) u44 44) u94 94) u108 108),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z596,Z3881,Z596,Z596⟩,⟨(R Z1252 u72 72),Z5081,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2376,Z7032,Z2376,Z2376⟩,⟨(R u57 Z3106 57),Z7759,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z738,(R Z4240 u56 56),Z738,Z738⟩,⟨(R u91 Z1591 91),(R Z5470 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2568,Z7165,Z2568,Z2568⟩,Z3283⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3546,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u82 Z931 82),(R Z4720 u56 56),(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R u101 Z1902 101),Z6788,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2748 u85 85),(R (R Z7377 u44 44) u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z475,Z3762,Z475,Z475⟩,⟨(R u82 Z1140 82),(R (R Z4846 u8 8) u72 72),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R (R Z2217 u108 108) u123 123),Z6930,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u57 Z2923 57),Z7674,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z645,(R (R Z3994 u8 8) u72 72),Z645,Z645⟩,⟨(R u91 Z1381 91),Z5109,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2411,Z7065,Z2411,Z2411⟩,⟨Z3155,Z7791,Z3155,Z3155⟩⟩,⟨⟨Z764,Z4404,Z764,Z764⟩,⟨Z1640,(R (R Z5764 u36 36) u56 56),Z1640,Z1640⟩,⟨Z2588,Z7228,Z2588,Z2588⟩,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3357,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z793,Z4536,Z793,Z793⟩,⟨(R (R Z1733 u36 36) u38 38),Z6714,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2647,Z7256,Z2647,Z2647⟩⟩,⟨⟨Z183,Z3615,Z183,Z183⟩,⟨Z985,(R (R Z4761 u8 8) u72 72),Z985,Z985⟩,⟨(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),Z6844,(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56)⟩,⟨Z2798,(R (R Z7438 u30 30) u94 94),Z2798,Z2798⟩⟩,⟨⟨Z509,Z3820,Z509,Z509⟩,⟨Z1194,(R (R Z4876 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u101 Z2313 101),(R (R Z6988 u30 30) u94 94),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2956 57),(R (R (R (R Z7714 u30 30) u44 44) u94 94) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z680,(R (R Z4038 u8 8) u72 72),Z680,Z680⟩,⟨(R u91 Z1427 91),(R Z5174 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u40 Z2449 40),(R (R (R (R Z7121 u30 30) u44 44) u94 94) u108 108),(R u40 Z2449 40),(R u40 Z2449 40)⟩,⟨Z3211,Z7835,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3420,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z822,(R Z4584 u36 36),Z822,Z822⟩,⟨Z1799,(R (R Z6737 u30 30) u94 94),Z1799,Z1799⟩,⟨Z2684,Z7290,Z2684,Z2684⟩⟩,⟨⟨(R Z294 u72 72),Z3665,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u82 Z1027 82),(R (R Z4782 u8 8) u72 72),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z2122,Z6876,Z2122,Z2122⟩,⟨Z2834,(R (R Z7471 u44 44) u108 108),Z2834,Z2834⟩⟩,⟨⟨Z560,Z3861,Z560,Z560⟩,⟨Z1229,(R (R (R Z4899 u8 8) u56 56) u72 72),Z1229,Z1229⟩,⟨Z2348,(R (R Z7018 u44 44) u108 108),Z2348,Z2348⟩,⟨(R (R Z3075 u44 44) u59 59),Z7740,(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4150 u36 36),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u27 Z1560 27),(R (R Z5273 u36 36) u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2525 121),Z7144,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3509,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z916 82),Z4668,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6761,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u37 Z2706 37),(R (R Z7350 u30 30) u94 94),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z429 u25 25),Z3719,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z2166 u108 108),Z6907,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2890,Z7646,Z2890,Z2890⟩⟩,⟨⟨Z608,Z3891,Z608,Z608⟩,⟨(R (R (R Z1329 u18 18) u25 25) u30 30),Z5085,(R (R (R Z1329 u18 18) u25 25) u30 30),(R (R (R Z1329 u18 18) u25 25) u30 30)⟩,⟨Z2380,(R (R Z7042 u30 30) u94 94),Z2380,Z2380⟩,⟨(R u57 Z3117 57),Z7763,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z749,Z4260,Z749,Z749⟩,⟨(R u91 Z1598 91),(R Z5667 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u82 Z2574 82),Z7170,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3564,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 Z935 82),Z4728,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u101 Z1937 101),Z6819,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7381 u44 44) u108 108),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z485,Z3776,Z485,Z485⟩,⟨(R u21 Z1150 21),(R (R Z4852 u8 8) u72 72),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R Z2222 u123 123),Z6941,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u121 Z2932 121),Z7680,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z651,(R (R Z4004 u8 8) u72 72),Z651,Z651⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5132,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2418,Z7072,Z2418,Z2418⟩,⟨Z3172,(R (R Z7819 u44 44) u108 108),Z3172,Z3172⟩⟩,⟨⟨Z770,Z4416,Z770,Z770⟩,⟨Z1650,(R (R Z5783 u36 36) u56 56),Z1650,Z1650⟩,⟨Z2606,Z7234,Z2606,Z2606⟩,Z3312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z801 u8 8),Z4544,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1750,Z6721,Z1750,Z1750⟩,⟨Z2662,(R (R Z7273 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨(R Z190 u72 72),Z3632,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1008,(R (R Z4765 u8 8) u72 72),Z1008,Z1008⟩,⟨(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),Z6854,(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56)⟩,⟨Z2802,(R (R Z7442 u30 30) u94 94),Z2802,Z2802⟩⟩,⟨⟨(R u27 Z518 27),Z3825,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1198 u85 85),(R (R Z4883 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2322 101),Z6996,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2976 121),(R (R Z7718 u30 30) u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z689,(R (R Z4046 u8 8) u72 72),Z689,Z689⟩,⟨Z1446,Z5178,Z1446,Z1446⟩,⟨Z2464,(R (R Z7126 u30 30) u94 94),Z2464,Z2464⟩,⟨(R Z3234 u59 59),Z7839,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3437,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z827 u72 72),Z4614,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1814 u103 103),Z6743,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2688,Z7303,Z2688,Z2688⟩⟩,⟨⟨Z298,Z3689,Z298,Z298⟩,⟨(R u82 Z1031 82),(R (R Z4792 u8 8) u72 72),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z2137,Z6883,Z2137,Z2137⟩,⟨Z2841,Z7475,Z2841,Z2841⟩⟩,⟨⟨Z576,Z3866,Z576,Z576⟩,⟨Z1236,(R (R Z4903 u8 8) u72 72),Z1236,Z1236⟩,⟨(R Z2355 u38 38),Z7022,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3093,(R (R Z7751 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R Z723 u94 94),Z4162,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u27 Z1570 27),Z5354,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2544,(R (R Z7155 u44 44) u108 108),Z2544,Z2544⟩,Z3267⟩⟩,⟨⟨⟨Z88,Z3517,Z88,Z88⟩,⟨(R u82 Z922 82),Z4688,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6772 u44 44) u108 108),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u37 Z2714 37),Z7356,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u65 Z443 65),Z3733,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1098 21),(R (R Z4824 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2170,Z6913,Z2170,Z2170⟩,⟨Z2898,(R (R Z7653 u44 44) u108 108),Z2898,Z2898⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z3978 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u82 Z1348 82),Z5093,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2389,Z7049,Z2389,Z2389⟩,⟨(R u121 Z3136 121),(R (R Z7776 u44 44) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z754,(R Z4300 u56 56),Z754,Z754⟩,⟨Z1624,Z5677,Z1624,Z1624⟩,⟨(R u82 Z2580 82),(R (R Z7181 u44 44) u108 108),(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3572,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z947 27),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u101 Z1941 101),Z6826,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2780,Z7385,Z2780,Z2780⟩⟩,⟨⟨Z491,Z3786,Z491,Z491⟩,⟨Z1156,(R (R Z4858 u8 8) u72 72),Z1156,Z1156⟩,⟨(R u37 Z2284 37),(R (R Z6971 u30 30) u94 94),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2942 121),(R (R (R (R Z7690 u30 30) u44 44) u94 94) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z660,(R (R (R Z4012 u8 8) u36 36) u72 72),Z660,Z660⟩,⟨(R u27 Z1399 27),(R Z5150 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2427,Z7079,Z2427,Z2427⟩,⟨Z3186,(R (R Z7823 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨Z774,(R Z4456 u56 56),Z774,Z774⟩,⟨(R Z1654 u94 94),(R Z5848 u56 56),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2621,(R (R Z7239 u30 30) u94 94),Z2621,Z2621⟩,Z3316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z806,(R Z4556 u36 36),Z806,Z806⟩,⟨Z1761,Z6726,Z1761,Z1761⟩,⟨Z2674,(R (R Z7277 u44 44) u108 108),Z2674,Z2674⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3639,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1014,(R (R Z4770 u8 8) u72 72),Z1014,Z1014⟩,⟨(R u121 Z2093 121),(R (R Z6867 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2806,Z7448,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z544 91),Z3837,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1202,(R (R Z4888 u8 8) u72 72),Z1202,Z1202⟩,⟨Z2332,Z7000,Z2332,Z2332⟩,⟨(R u121 Z2980 121),(R (R Z7724 u30 30) u94 94),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z701,Z4080,Z701,Z701⟩,⟨(R (R (R Z1494 u85 85) u89 89) u94 94),Z5184,(R (R (R Z1494 u85 85) u89 89) u94 94),(R (R (R Z1494 u85 85) u89 89) u94 94)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7132,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3246,Z7846,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3446,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4644,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1848,Z6748,Z1848,Z1848⟩,⟨Z2693,Z7337,Z2693,Z2693⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3694,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1035,(R (R Z4796 u8 8) u72 72),Z1035,Z1035⟩,⟨Z2150,(R (R Z6890 u30 30) u94 94),Z2150,Z2150⟩,⟨(R Z2853 u103 103),Z7482,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R Z589 u44 44),Z3875,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1248 u72 72),Z5071,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2367,Z7027,Z2367,Z2367⟩,⟨(R (R Z3101 u108 108) u123 123),Z7755,(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨Z729,Z4178,Z729,Z729⟩,⟨(R u91 Z1584 91),(R Z5412 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2555,Z7159,Z2555,Z2555⟩,Z3274⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3524,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u82 Z926 82),(R Z4710 u56 56),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u101 Z1893 101),(R (R Z6782 u30 30) u94 94),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2732 101),Z7360,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z460,Z3750,Z460,Z460⟩,⟨(R (R Z1121 u18 18) u30 30),(R (R (R Z4839 u8 8) u36 36) u72 72),(R (R Z1121 u18 18) u30 30),(R (R Z1121 u18 18) u30 30)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z6921 u30 30) u94 94),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R Z2908 u104 104),(R (R Z7670 u44 44) u108 108),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z621,(R (R Z3986 u8 8) u72 72),Z621,Z621⟩,⟨(R u27 Z1365 27),Z5099,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2401,Z7058,Z2401,Z2401⟩,⟨(R u121 Z3143 121),(R (R Z7781 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z759,Z4366,Z759,Z759⟩,⟨(R Z1629 u30 30),Z5736,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2584,Z7192,Z2584,Z2584⟩,Z3304⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3579,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z967 91),(R (R Z4753 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u40 (R u37 Z1961 37) 40),(R (R Z6833 u30 30) u94 94),(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,⟨Z2790,Z7395,Z2790,Z2790⟩⟩,⟨⟨Z498,Z3792,Z498,Z498⟩,⟨(R u21 Z1164 21),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z2291 37),Z6976,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2948 57),(R (R Z7695 u30 30) u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z669,(R (R Z4023 u8 8) u72 72),Z669,Z669⟩,⟨(R u27 Z1403 27),(R Z5154 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2433 u103 103),(R (R Z7111 u44 44) u108 108),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3196,(R (R Z7827 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z778,Z4480,Z778,Z778⟩,⟨(R Z1658 u94 94),Z5852,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2630,(R (R Z7246 u30 30) u94 94),Z2630,Z2630⟩,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3351,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z787,(R Z4516 u36 36),Z787,Z787⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5869 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2644 u123 123),Z7253,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨Z176,Z3596,Z176,Z176⟩,⟨(R u91 Z979 91),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1972 37),(R (R Z6841 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2795,(R (R Z7434 u30 30) u94 94),Z2795,Z2795⟩⟩,⟨⟨Z506,Z3816,Z506,Z506⟩,⟨Z1183,(R (R Z4869 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u101 Z2307 101),(R (R Z6983 u30 30) u94 94),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2953 57),(R (R Z7703 u30 30) u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z675,(R (R (R Z4034 u8 8) u56 56) u72 72),Z675,Z675⟩,⟨(R u91 Z1424 91),Z5165,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u40 Z2443 40),Z7116,(R u40 Z2443 40),(R u40 Z2443 40)⟩,⟨(R Z3208 u94 94),(R (R Z7832 u44 44) u108 108),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3413,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z815,(R (R Z4574 u36 36) u56 56),Z815,Z815⟩,⟨(R Z1787 u36 36),Z6731,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2680,Z7285,Z2680,Z2680⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3649,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1022,(R (R Z4777 u8 8) u72 72),Z1022,Z1022⟩,⟨(R u121 Z2109 121),Z6872,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2830 u56 56),(R (R Z7468 u44 44) u108 108),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3858,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R (R Z4894 u8 8) u56 56) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2341,Z7008,Z2341,Z2341⟩,⟨Z3063,Z7735,Z3063,Z3063⟩⟩,⟨⟨Z710,Z4126,Z710,Z710⟩,⟨(R u27 Z1554 27),Z5191,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),(R (R Z7138 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3472,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z911 82),Z4662,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R Z1867 u104 104),Z6758,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2699,(R (R (R (R Z7346 u30 30) u44 44) u94 94) u108 108),Z2699,Z2699⟩⟩,⟨⟨(R Z352 u103 103),Z3713,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u21 Z1053 21),(R (R (R Z4809 u8 8) u56 56) u72 72),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z2163,Z6899,Z2163,Z2163⟩,⟨Z2886,(R (R Z7640 u30 30) u94 94),Z2886,Z2886⟩⟩,⟨⟨Z602,Z3882,Z602,Z602⟩,⟨(R Z1253 u72 72),Z5082,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2377,Z7034,Z2377,Z2377⟩,⟨(R u57 Z3110 57),Z7760,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z739,Z4244,Z739,Z739⟩,⟨(R u91 Z1592 91),Z5491,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2570,Z7166,Z2570,Z2570⟩,(R Z3285 u56 56)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3550,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u82 Z932 82),Z4722,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R u101 Z1903 101),Z6789,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2753,(R (R Z7378 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z478,Z3763,Z478,Z478⟩,⟨(R (R Z1145 u85 85) u94 94),(R (R Z4847 u8 8) u72 72),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R (R Z2219 u108 108) u123 123),Z6934,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u57 Z2926 57),Z7675,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z647,(R (R Z3996 u8 8) u72 72),Z647,Z647⟩,⟨(R u91 Z1387 91),Z5112,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2412,Z7067,Z2412,Z2412⟩,⟨Z3158,Z7794,Z3158,Z3158⟩⟩,⟨⟨Z765,(R Z4406 u56 56),Z765,Z765⟩,⟨Z1641,(R (R Z5775 u36 36) u56 56),Z1641,Z1641⟩,⟨Z2594,(R (R Z7231 u44 44) u108 108),Z2594,Z2594⟩,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3359,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z796,(R Z4538 u56 56),Z796,Z796⟩,⟨(R (R Z1734 u36 36) u38 38),Z6715,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2649,(R (R Z7258 u44 44) u108 108),Z2649,Z2649⟩⟩,⟨⟨Z187,Z3616,Z187,Z187⟩,⟨Z989,(R (R Z4762 u8 8) u72 72),Z989,Z989⟩,⟨(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),Z6845,(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40)⟩,⟨Z2799,(R (R Z7439 u30 30) u94 94),Z2799,Z2799⟩⟩,⟨⟨Z510,Z3821,Z510,Z510⟩,⟨(R Z1195 u85 85),(R (R (R Z4879 u8 8) u56 56) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z2316 101),(R (R Z6990 u30 30) u94 94),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2973 121),(R (R (R (R Z7715 u30 30) u44 44) u94 94) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z682,(R (R Z4040 u8 8) u72 72),Z682,Z682⟩,⟨(R u91 Z1428 91),Z5175,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u40 Z2450 40),(R (R Z7122 u30 30) u94 94),(R u40 Z2450 40),(R u40 Z2450 40)⟩,⟨Z3219,Z7836,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3432,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z824 u72 72),(R Z4588 u36 36),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1800,Z6738,Z1800,Z1800⟩,⟨Z2685,(R (R Z7296 u30 30) u94 94),Z2685,Z2685⟩⟩,⟨⟨(R Z295 u72 72),Z3666,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u82 Z1028 82),(R (R Z4783 u8 8) u72 72),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z2126,Z6878,Z2126,Z2126⟩,⟨Z2836,(R (R Z7472 u44 44) u108 108),Z2836,Z2836⟩⟩,⟨⟨Z565,Z3862,Z565,Z565⟩,⟨Z1231,(R (R (R Z4900 u8 8) u56 56) u72 72),Z1231,Z1231⟩,⟨(R Z2350 u38 38),(R (R Z7019 u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R (R Z3076 u44 44) u59 59),(R (R Z7748 u44 44) u108 108),(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4152 u36 36),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u27 Z1564 27),Z5282,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2529 121),(R (R Z7152 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3510,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z918 82),Z4670,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u37 Z1879 37),Z6762,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2708 37),(R (R Z7351 u30 30) u94 94),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u65 Z434 65),Z3721,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4819 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z2167 u108 108),(R (R Z6910 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨Z2892,Z7647,Z2892,Z2892⟩⟩,⟨⟨Z612,(R (R Z3895 u8 8) u72 72),Z612,Z612⟩,⟨(R (R Z1330 u25 25) u30 30),Z5088,(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨Z2381,Z7043,Z2381,Z2381⟩,⟨(R u57 Z3118 57),Z7764,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z751,Z4272,Z751,Z751⟩,⟨Z1603,(R (R Z5668 u36 36) u56 56),Z1603,Z1603⟩,⟨(R u82 Z2577 82),Z7176,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3568,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z936,Z4730,Z936,Z936⟩,⟨(R u101 Z1938 101),(R (R Z6822 u44 44) u108 108),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7382 u44 44) u108 108),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z486,Z3780,Z486,Z486⟩,⟨(R u21 Z1151 21),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2276,Z6942,Z2276,Z2276⟩,⟨(R u121 Z2933 121),Z7682,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z654,(R (R Z4006 u8 8) u72 72),Z654,Z654⟩,⟨(R u27 Z1395 27),Z5135,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2420,(R (R Z7075 u44 44) u108 108),Z2420,Z2420⟩,⟨Z3175,(R (R Z7820 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨Z771,Z4418,Z771,Z771⟩,⟨Z1651,(R (R Z5784 u36 36) u56 56),Z1651,Z1651⟩,⟨Z2613,Z7235,Z2613,Z2613⟩,Z3313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3376,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z802 u8 8),Z4546,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1752,Z6722,Z1752,Z1752⟩,⟨(R (R Z2668 u36 36) u56 56),(R (R Z7274 u44 44) u108 108),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨Z191,Z3633,Z191,Z191⟩,⟨Z1009,(R (R Z4766 u8 8) u72 72),Z1009,Z1009⟩,⟨(R u57 Z2067 57),(R (R Z6863 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2803,Z7444,Z2803,Z2803⟩⟩,⟨⟨(R u27 Z522 27),Z3830,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1199,(R (R (R Z4885 u8 8) u56 56) u72 72),Z1199,Z1199⟩,⟨Z2325,Z6997,Z2325,Z2325⟩,⟨(R u121 Z2977 121),(R (R Z7719 u30 30) u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4048 u8 8) u72 72),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1447,Z5180,Z1447,Z1447⟩,⟨Z2465,Z7128,Z2465,Z2465⟩,⟨Z3239,Z7840,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3439,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z828 u72 72),Z4616,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1815,Z6744,Z1815,Z1815⟩,⟨Z2690,(R (R Z7332 u30 30) u94 94),Z2690,Z2690⟩⟩,⟨⟨Z300,Z3690,Z300,Z300⟩,⟨Z1032,(R (R Z4793 u8 8) u72 72),Z1032,Z1032⟩,⟨(R Z2140 u44 44),Z6884,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2845,Z7476,Z2845,Z2845⟩⟩,⟨⟨Z582,Z3868,Z582,Z582⟩,⟨Z1238,Z5065,Z1238,Z1238⟩,⟨Z2356,Z7023,Z2356,Z2356⟩,⟨Z3096,(R (R Z7752 u44 44) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z724,Z4170,Z724,Z724⟩,⟨(R u27 Z1571 27),(R (R Z5378 u36 36) u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2547,(R (R Z7156 u44 44) u108 108),Z2547,Z2547⟩,Z3268⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3519,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u82 Z923 82),(R Z4696 u56 56),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u101 Z1890 101),Z6774,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7357,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u65 Z450 65),Z3743,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1099 21),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2181,Z6914,Z2181,Z2181⟩,⟨Z2900,(R (R Z7667 u44 44) u108 108),Z2900,Z2900⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z3980 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u82 Z1353 82),Z5095,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2392,Z7050,Z2392,Z2392⟩,⟨(R u121 Z3137 121),(R (R Z7777 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z755,Z4304,Z755,Z755⟩,⟨Z1626,(R (R Z5713 u36 36) u56 56),Z1626,Z1626⟩,⟨Z2581,Z7182,Z2581,Z2581⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3574,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z953 27),(R (R (R Z4747 u8 8) u56 56) u72 72),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R Z1957 u104 104),(R (R Z6829 u30 30) u94 94),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2781,Z7386,Z2781,Z2781⟩⟩,⟨⟨Z492,Z3787,Z492,Z492⟩,⟨Z1158,(R (R (R Z4859 u8 8) u36 36) u72 72),Z1158,Z1158⟩,⟨(R u37 Z2285 37),Z6972,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7691 u30 30) u94 94),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z665,(R (R Z4016 u8 8) u72 72),Z665,Z665⟩,⟨(R u27 Z1400 27),(R Z5151 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2429 u103 103),Z7081,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3187,(R (R Z7824 u44 44) u108 108),Z3187,Z3187⟩⟩,⟨⟨Z775,Z4460,Z775,Z775⟩,⟨(R Z1655 u94 94),(R Z5849 u56 56),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2623,(R (R (R (R Z7241 u30 30) u44 44) u94 94) u108 108),Z2623,Z2623⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3384,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z807,(R Z4560 u36 36),Z807,Z807⟩,⟨Z1762,Z6727,Z1762,Z1762⟩,⟨Z2675,Z7279,Z2675,Z2675⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3641,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u82 Z1016 82),(R (R Z4772 u8 8) u72 72),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u121 Z2096 121),(R (R Z6868 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2821,Z7449,Z2821,Z2821⟩⟩,⟨⟨(R u91 Z546 91),Z3839,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1203,(R (R Z4889 u8 8) u72 72),Z1203,Z1203⟩,⟨Z2333,(R (R Z7002 u44 44) u108 108),Z2333,Z2333⟩,⟨(R u121 Z2981 121),(R (R Z7727 u30 30) u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z702,(R Z4084 u36 36),Z702,Z702⟩,⟨(R (R (R Z1495 u85 85) u89 89) u94 94),(R Z5187 u56 56),(R (R (R Z1495 u85 85) u89 89) u94 94),(R (R (R Z1495 u85 85) u89 89) u94 94)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7133,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3247,Z7848,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3456,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4648,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1854,Z6749,Z1854,Z1854⟩,⟨Z2695,Z7339,Z2695,Z2695⟩⟩,⟨⟨(R Z347 u72 72),Z3696,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1040,(R (R Z4797 u8 8) u72 72),Z1040,Z1040⟩,⟨Z2152,Z6892,Z2152,Z2152⟩,⟨(R Z2855 u103 103),Z7483,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R Z591 u44 44),Z3876,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1249,Z5072,Z1249,Z1249⟩,⟨Z2368,Z7029,Z2368,Z2368⟩,⟨(R (R Z3102 u108 108) u123 123),Z7756,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨Z732,Z4180,Z732,Z732⟩,⟨(R u91 Z1585 91),(R Z5427 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2558,Z7160,Z2558,Z2558⟩,Z3276⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3525,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u82 Z927 82),(R Z4712 u56 56),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u101 Z1898 101),Z6783,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2734 101),Z7361,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z463,Z3756,Z463,Z463⟩,⟨(R u82 Z1133 82),(R (R Z4840 u8 8) u72 72),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z2207,Z6922,Z2207,Z2207⟩,⟨(R Z2909 u104 104),(R (R Z7671 u44 44) u108 108),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z628,(R (R Z3988 u8 8) u72 72),Z628,Z628⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5100,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2403,(R (R Z7061 u44 44) u108 108),Z2403,Z2403⟩,⟨(R u121 Z3144 121),Z7784,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z760,Z4372,Z760,Z760⟩,⟨(R Z1630 u30 30),Z5737,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u82 Z2585 82),(R (R Z7195 u44 44) u108 108),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3305⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3589,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z970 91),(R (R Z4754 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u40 (R u37 Z1962 37) 40),(R (R Z6834 u30 30) u94 94),(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,⟨Z2791,Z7397,Z2791,Z2791⟩⟩,⟨⟨Z499,Z3799,Z499,Z499⟩,⟨Z1168,(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),Z1168,Z1168⟩,⟨(R u37 Z2294 37),Z6978,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2949 57),(R (R Z7696 u30 30) u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z670,(R (R Z4024 u8 8) u72 72),Z670,Z670⟩,⟨(R u27 Z1404 27),(R Z5155 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2434 u103 103),Z7112,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3198,(R (R Z7828 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z780,(R Z4500 u56 56),Z780,Z780⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5853 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2632,Z7248,Z2632,Z2632⟩,Z3326⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38090 ok38090)
