import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s14081 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 120958090969136) (lf 286725) (lf 286725)) (lf 61026184060943) (lf 69825498701855) (lf 3375481)) (node (lf 1206988890263601156) (lf 1414197357364863002) (lf 131407076245678) (lf 878304193998700596)) (node (lf 10330428896601853558792) (lf 7896134315035445444742) (lf 2089087) (lf 6420223628153316507676)) (node (lf 88255274414894044227608610) (lf 14430134471) (lf 3162395) (lf 140746616209416))) (node (node (node (lf 2483101701) (lf 140753461313646) (lf 2483101701) (lf 2483101701)) (lf 4362477615) (lf 6510338141) (lf 3506559)) (node (lf 79724190736521) (lf 4362592315) (lf 8389599349) (lf 1135014321366990912)) (node (lf 120409073901723) (lf 1695939) (lf 8658083961) (lf 9371729701549977747484)) (node (lf 6912548903) (lf 16711950549) (lf 3195205) (lf 90169349013516))) (node (node (node (lf 13221666949) (lf 130855172161606) (lf 13221666949) (lf 13221666949)) (lf 101716973625493) (lf 16443547845) (lf 138551552508028)) (node (lf 945840594210685075) (lf 17114325151) (lf 16443547829) (lf 1144037463741677664)) (node (lf 86322065875085) (lf 14966972559) (lf 141304358772929) (lf 9298113862040845713436)) (node (lf 92919941079177) (lf 14967087323) (lf 3359063) (lf 90169483231246))) (node (node (lf 9740205152082650513412) (lf 4362543145) (lf 16913301676) (lf 1026927927893983260)) (node (lf 7822230220957885309074) (lf 1859779) (lf 16980598971) (lf 1116978479159509020)) (node (lf 122606218043535) (lf 14832804051) (lf 3211529) (lf 8265096200508301541416)) (node (lf 1417261) (lf 68725718556701) (lf 3490145) (lf 7231862348601457147924)))) (node (node (node (node (lf 1106053) (lf 122058944790596) (lf 1106053) (lf 1106053)) (lf 11879702671) (lf 105785658228184424664121374) (lf 3473785)) (node (lf 94567664820356) (lf 4362559541) (lf 1056817) (lf 1026927929504596020)) (node (lf 101715094446217) (lf 1646665) (lf 141304358985967) (lf 8264898035527627112476)) (node (lf 99517145063587) (lf 999917328870719638) (lf 3375401) (lf 122054918258696))) (node (node (node (lf 4630618117) (lf 120958090969136) (lf 4630618117) (lf 4630618117)) (lf 106114751783081) (lf 17248821471) (lf 107213927612460)) (node (lf 792713258540826760) (lf 4228243487) (lf 8389566565) (lf 1008916280780783688)) (node (lf 981886983818403986) (lf 1695823) (lf 8658067577) (lf 9150422815860589019164)) (node (lf 15503515811) (lf 16711950537) (lf 3342661) (lf 122055186694156))) (node (node (node (lf 4764852231) (lf 140752253354076) (lf 4764852231) (lf 4764852231)) (lf 134152768102548) (lf 1892455) (lf 878307490654584856)) (node (lf 46731190542357) (lf 141300197695665) (lf 1693423836756607032) (lf 1135043458626453624)) (node (lf 86321998758028) (lf 5839167571) (lf 141303956119745) (lf 8412724189696705167388)) (node (lf 101716705222793) (lf 14967070931) (lf 3490135) (lf 8117360104038119899150))) (node (node (lf 110511187435657) (lf 8120639513) (lf 1957999) (lf 900827138461597726)) (node (lf 2080579607) (lf 11953868501719538221060) (lf 1144052860663316666) (lf 1008898685172187176)) (node (lf 999903581552427150) (lf 14832804037) (lf 3195149) (lf 76974940848136)) (node (lf 3020201997) (lf 12839492374438441811996) (lf 3359079) (lf 120956614574106)))) (node (node (node (node (lf 1335431) (lf 1622086) (lf 1335431) (lf 1335431)) (lf 16040452263) (lf 140202699612319) (lf 3219847)) (node (lf 9961593097067773902854) (lf 3959857197) (lf 811091) (lf 1135014320964337722)) (node (lf 828746454143238280) (lf 4899512329) (lf 141304358756543) (lf 7379472334386467536924)) (node (lf 125906229469349) (lf 14430150809) (lf 3391797) (lf 81373255860236))) (node (node (node (lf 9463472261) (lf 140749300564016) (lf 9463472261) (lf 9463472261)) (lf 106114751766673) (lf 15369789603) (lf 107215269789760)) (node (lf 96766755192968) (lf 12953575599) (lf 16980582645) (lf 1135017070347386952)) (node (lf 1946378261) (lf 647183) (lf 8658034785) (lf 7896107269240841109532)) (node (lf 26940786663433) (lf 1117015867253227720) (lf 3162443) (lf 8117360102938608271372))) (node (node (lf 13355786375) (lf 1515687) (lf 131407143526599) (lf 878294296783290396)) (node (lf 99516339626131) (lf 140750441922736) (lf 16712114361) (lf 756690508969213980)) (node (lf 1302559) (lf 14698602707) (lf 1157564758855778496) (lf 9150611967044938924060)) (node (lf 828755251310133384) (lf 16846119067) (lf 3277149) (lf 122055320911886))) (node (node (lf 7379382255801213173892) (lf 16711622837) (lf 7449927727) (lf 900827139132686376)) (node (lf 14429659287) (lf 1026930679425286276) (lf 17249050875) (lf 7379409283991684235292)) (node (lf 1368227) (lf 14295802005) (lf 3162383) (lf 81372987424776)) (node (lf 11611185293) (lf 1008927827197329564) (lf 3285391) (lf 96768029491236)))) (node (node (node (node (lf 1597603) (lf 130856782774366) (lf 1597603) (lf 1597603)) (lf 131404458745999) (lf 9371954918371161194654) (lf 3383707)) (node (lf 783713206245908614) (lf 8389140533) (lf 2056419) (lf 1008913531800387648)) (node (lf 102815008792731) (lf 13490495625) (lf 2105473) (lf 8264925057125391384604)) (node (lf 8412526037914533249156) (lf 16711868617) (lf 3359035) (lf 81373255860236))) (node (node (node (lf 10000375941) (lf 130855037943876) (lf 10000375941) (lf 10000375941)) (lf 864788446912544912) (lf 1603345245797105700) (lf 123158389719136)) (node (lf 10134659219) (lf 12819325087) (lf 16980549861) (lf 1144030866671910996)) (node (lf 1946329101) (lf 14966972615) (lf 141304359002337) (lf 9371846795140289593372)) (node (lf 10920688686960707141640) (lf 6241869907) (lf 3244369) (lf 120955675049996))) (node (node (lf 13356032135) (lf 104465954029718) (lf 127008761233574) (lf 878307490923020316)) (node (lf 117110136316053) (lf 581699) (lf 8389615675) (lf 900805697045331996)) (node (lf 52231030431759) (lf 64327672045637) (lf 3252619) (lf 9372062967922403770396)) (node (lf 11678351522) (lf 68725987057755) (lf 3211615) (lf 96766955749396))) (node (node (lf 122891) (lf 12416524441) (lf 140203773452463) (lf 900827139401121836)) (node (lf 14429642887) (lf 56630687899719) (lf 141304224719069) (lf 8412426952121298173980)) (node (lf 29140078370853) (lf 1761367) (lf 3391763) (lf 120955406614536)) (node (lf 11879686309) (lf 1826911) (lf 3391859) (lf 1343524))))) (node (node (node (node (node (lf 155655) (lf 122057602613296) (lf 155655) (lf 155655)) (lf 91277957943850287122137102) (lf 69825364418591) (lf 3408249)) (node (lf 9887652997285959254020) (lf 12819325083) (lf 139654017433774) (lf 878307492533633076)) (node (lf 84122774184073) (lf 8486430125394151096454) (lf 14093889002893577404478) (lf 6862945485923151052828)) (node (lf 88255274378863047984037892) (lf 14967038151) (lf 3195163) (lf 107761266884616))) (node (node (node (lf 4630585349) (lf 96768029491236) (lf 4630585349) (lf 4630585349)) (lf 4362477609) (lf 8657838175) (lf 107212853870620)) (node (lf 97316511015053) (lf 8523358271) (lf 8121131109) (lf 1144021520621748288)) (node (lf 837756402579759250) (lf 1794255) (lf 70927023808609) (lf 7822257242551085383708)) (node (lf 6912598055) (lf 15101239449) (lf 3227973) (lf 96766418878476))) (node (node (node (lf 13221798021) (lf 140750776959046) (lf 13221798021) (lf 13221798021)) (lf 134702322458773) (lf 16443547813) (lf 139651064135806)) (node (lf 1220629) (lf 1581121) (lf 16443416757) (lf 1135032463510175844)) (node (lf 121506572230805) (lf 16040714383) (lf 141304224751841) (lf 9371900838335818137628)) (node (lf 97318121824393) (lf 14832853203) (lf 3408215) (lf 96766553096206))) (node (node (lf 84122371432583) (lf 8120705081) (lf 1867948) (lf 1116999920441557020)) (node (lf 7822230218758660702340) (lf 1613893) (lf 17114816731) (lf 1144000076923781148)) (node (lf 999886538786652302) (lf 14295916741) (lf 3227913) (lf 9298113868637915480104)) (node (lf 3288703013) (lf 12839366271999406669852) (lf 3514795) (lf 96766955749396)))) (node (node (node (node (lf 1204357) (lf 1605700) (lf 1204357) (lf 1204357)) (lf 16040468655) (lf 105785658228184424395685918) (lf 3506553)) (node (lf 94568470151309) (lf 4362559533) (lf 202318730346544) (lf 1116999922052169780)) (node (lf 10268876937) (lf 4899528773) (lf 141304358985951) (lf 9150341751067296202780)) (node (lf 99517413499043) (lf 15101255893) (lf 3424553) (lf 130851011411976))) (node (node (node (lf 2483200005) (lf 8781641067768174051376) (lf 2483200005) (lf 2483200005)) (lf 97318524493969) (lf 17248821469) (lf 107214061830190)) (node (lf 79724123619464) (lf 8523341871) (lf 8389566549) (lf 1026930679290298440)) (node (lf 981886983952621714) (lf 647239) (lf 70926889590881) (lf 9297996768450533867548)) (node (lf 15503581351) (lf 15101141145) (lf 3162439) (lf 1146892))) (node (node (node (lf 9597689991) (lf 130856782774366) (lf 9597689991) (lf 9597689991)) (lf 134152566636692) (lf 61029808365639) (lf 900827138058944536)) (node (lf 46732801155093) (lf 106115624272048) (lf 206716307144760) (lf 1144050657881211000)) (node (lf 120956816408724) (lf 6107619411) (lf 1157564759124410592) (lf 9150593952646429409308)) (node (lf 6789194545579406164104) (lf 16846151899) (lf 3539287) (lf 96766553096206))) (node (node (lf 110512261177481) (lf 12953526453) (lf 7449960551) (lf 878296496611885096)) (node (lf 5838675991) (lf 11953940559313576148996) (lf 2072701) (lf 6198817663272125448220)) (node (lf 1335331) (lf 16443482325) (lf 3244301) (lf 76974940848136)) (node (lf 11879686309) (lf 139103322218709) (lf 3408231) (lf 1261594)))) (node (node (node (node (lf 1597575) (lf 1802332) (lf 1597575) (lf 1597575)) (lf 16040583343) (lf 140202699579551) (lf 3391869)) (node (lf 9961593105863866925062) (lf 8389091373) (lf 1666398940121808978) (lf 900827140743299136)) (node (lf 1269787) (lf 13490512069) (lf 1153061709118554302) (lf 6862972507520915324956)) (node (lf 125906229502117) (lf 15101255881) (lf 3359031) (lf 6493920523659648335884))) (node (node (node (lf 10000343173) (lf 108864805060676) (lf 10000343173) (lf 10000343173)) (lf 106114751733905) (lf 15504007331) (lf 109964250185800)) (node (lf 96766755176584) (lf 12953575583) (lf 16712114405) (lf 1144024269602144328)) (node (lf 1946378253) (lf 7449731143) (lf 8658034753) (lf 8265042150715703230492)) (node (lf 26940786647049) (lf 1117015867118911640) (lf 3342667) (lf 96766418878476))) (node (node (lf 10134610055) (lf 1515671) (lf 131407143297191) (lf 878297595318222876)) (node (lf 99516339658901) (lf 1153027620231119024) (lf 17249018041) (lf 774704907478728732)) (node (lf 52228882915351) (lf 8043744303020015894674) (lf 1157563659344150720) (lf 9298185919634883772444)) (node (lf 828759099802157192) (lf 9224371956933029675162) (lf 3293533) (lf 130851414065166))) (node (node (lf 7379454313395251101828) (lf 12953526441) (lf 8523735087) (lf 1026927928699289640)) (node (lf 10671546515) (lf 8412670170696942895236) (lf 141304224768221) (lf 7822131141761518780444)) (node (lf 1859747) (lf 16443416725) (lf 3211535) (lf 84671522357256)) (node (lf 1417381) (lf 1135030266232520860) (lf 3441009) (lf 107763145932836)))) (node (node (node (node (lf 873787397950718084) (lf 140752387571806) (lf 873787397950718084) (lf 873787397950718084)) (lf 8781505959783715618958) (lf 9371954918371161129118) (lf 3408255)) (node (lf 927837190414786694) (lf 8389042221) (lf 1859795) (lf 1026927930309902400)) (node (lf 102814874558611) (lf 110514207752328) (lf 70927023841401) (lf 8412499009715336232988)) (node (lf 8412526040113556504708) (lf 14430052505) (lf 3350935) (lf 84671790792716))) (node (node (node (lf 11074117765) (lf 140750642741316) (lf 11074117765) (lf 11074117765)) (lf 3557072917) (lf 13134604253569890156580) (lf 125357412974692)) (node (lf 10403094675) (lf 17114325179) (lf 16980549845) (lf 1135024766928781398)) (node (lf 51129237020685) (lf 16040714439) (lf 141304359002305) (lf 8265096193911231774748)) (node (lf 10920724715757726105608) (lf 8255152219) (lf 3260753) (lf 122055186694156))) (node (node (lf 1122313) (lf 3825639465) (lf 1071983720075411622) (lf 900827138327379996)) (node (lf 117110136348821) (lf 1614019) (lf 8523833403) (lf 954848892573876252)) (node (lf 87421577519247) (lf 51132995510293) (lf 3514795) (lf 9372080982320913285148)) (node (lf 12483674284) (lf 68725987057749) (lf 3277151) (lf 107762072190996))) (node (node (lf 221195) (lf 16711622825) (lf 140203773255855) (lf 1026927928967725100)) (node (lf 7895918115861830975622) (lf 98530627489893313900199942) (lf 17249050845) (lf 9150296715071022415900)) (node (lf 55528357437477) (lf 1540282755446358038) (lf 3375385) (lf 122054918258696)) (node (lf 11879686285) (lf 53332690034775) (lf 3506547) (lf 130852890460196))))) (node (node (node (node (node (lf 286727) (lf 1441840) (lf 286727) (lf 286727)) (lf 11879702695) (lf 105785658228184424664186958) (lf 3424633)) (node (lf 95118293082253) (lf 16845856923) (lf 1056879) (lf 900827139937992756)) (node (lf 10268893333) (lf 8486466154191170060422) (lf 14093889002893577273406) (lf 7379454319987958022172)) (node (lf 88255274414894044026257412) (lf 14967038103) (lf 3227941) (lf 108860778528776))) (node (node (node (lf 1409392645) (lf 107763951239216) (lf 1409392645) (lf 1409392645)) (lf 97318524526761) (lf 8657838173) (lf 107212988088350)) (node (lf 97316511015049) (lf 4228341807) (lf 8121131093) (lf 954873085252239432)) (node (lf 981871590655615122) (lf 1794243) (lf 8658083937) (lf 8264979100320919928860)) (node (lf 11745435815) (lf 16711852233) (lf 3260741) (lf 107761535320076))) (node (node (node (lf 1006706695) (lf 122060555403356) (lf 1006706695) (lf 1006706695)) (lf 101167217803412) (lf 15369543845) (lf 878287699444989976)) (node (lf 46730922074131) (lf 8657575985) (lf 2039929) (lf 1144039662764933220)) (node (lf 121506572230797) (lf 794697) (lf 141304224751809) (lf 8265105201110486532124)) (node (lf 97318121808009) (lf 16846135515) (lf 3424599) (lf 107761669537806))) (node (node (lf 110512261111941) (lf 3825541145) (lf 2064556) (lf 1135014318951071772)) (node (lf 7822230220957683957892) (lf 55531042054213) (lf 17114816699) (lf 1008893187614048286)) (node (lf 999903581552459926) (lf 14295916693) (lf 3326217) (lf 9298167911833444024360)) (node (lf 26941055082509) (lf 12839492374438441861148) (lf 3391845) (lf 107762072190996)))) (node (node (node (node (lf 1335429) (lf 130855037943876) (lf 1335429) (lf 1335429)) (lf 131403519221903) (lf 140202833862871) (lf 3539321)) (node (lf 94568470126724) (lf 4362559517) (lf 1007733) (lf 1135014320561684532)) (node (lf 12416393365) (lf 40136939708425) (lf 141304358887647) (lf 9297915703657241051164)) (node (lf 99517413531813) (lf 14430150857) (lf 3457321) (lf 7231763265011608305676))) (node (node (node (lf 4630683653) (lf 122057602613296) (lf 4630683653) (lf 4630683653)) (lf 106114751783057) (lf 6913040483) (lf 107214464483380)) (node (lf 792713258540826760) (lf 8523341855) (lf 7852564565) (lf 1035937878545055816)) (node (lf 1286173) (lf 778319) (lf 8658067553) (lf 9371783744745506291740)) (node (lf 1384489) (lf 16711950489) (lf 3211591) (lf 140746884644876))) (node (node (node (lf 10134560903) (lf 140752387571806) (lf 10134560903) (lf 10134560903)) (lf 1396149973103722518) (lf 1612349146651181094) (lf 954870333587488792)) (node (lf 46732801187861) (lf 1153027620231119024) (lf 206716776947768) (lf 1144052856904466556)) (node (lf 120956816408716) (lf 14430150867) (lf 1157564759124410560) (lf 9298167905236374257692)) (node (lf 828759099802173604) (lf 14967070875) (lf 3178845) (lf 107761669537806))) (node (node (lf 110512261243017) (lf 12416622761) (lf 7449960495) (lf 878300894658461736)) (node (lf 5838725143) (lf 1026937276696404162) (lf 8658067549) (lf 6420178592157042720796)) (node (lf 1351843) (lf 14832803989) (lf 3260685) (lf 78074452492296)) (node (lf 11879686285) (lf 139103053717661) (lf 3424615) (lf 107762474844186)))) (node (node (node (node (lf 1335443) (lf 130856648556636) (lf 1335443) (lf 1335443)) (lf 16040452239) (lf 9371954918371161194702) (lf 3416479)) (node (lf 9961593105864873598986) (lf 4362510381) (lf 2056437) (lf 954870336271843392)) (node (lf 85232590831888008332066826) (lf 110514274869385) (lf 1153061709118423230) (lf 7822203199355556839452)) (node (lf 6641602578041397330052) (lf 16711950551) (lf 3408183) (lf 7231790286609372577804))) (node (node (node (lf 11074084997) (lf 120959433146436) (lf 11074084997) (lf 11074084997)) (lf 864788446912544936) (lf 1035953273856082082) (lf 116561319952468)) (node (lf 1812111379) (lf 17114341567) (lf 16712114389) (lf 1117009268907638868)) (node (lf 51129237069837) (lf 5302181903) (lf 8657838145) (lf 9150485866255372320796)) (node (lf 31338833158153) (lf 1794139) (lf 3178833) (lf 107761535320076))) (node (node (lf 13355835527) (lf 1564839) (lf 130857387704518) (lf 878300893853155356)) (node (lf 117108525703317) (lf 140750441873584) (lf 140754200461496) (lf 783712106733486108)) (node (lf 52228882915343) (lf 1744981) (lf 3162371) (lf 9371972895929856196636)) (node (lf 12550791341) (lf 1810525) (lf 3342685) (lf 140747018862606))) (node (node (lf 7379454317793297612932) (lf 12953526425) (lf 61030076833839) (lf 1135014319756378152)) (node (lf 14429642899) (lf 1026937276495052932) (lf 16980599005) (lf 7895918118056491204636)) (node (lf 1351717) (lf 121510330671253) (lf 3244303) (lf 96766150443016)) (node (lf 1417357) (lf 1135028616763703452) (lf 3457393) (lf 120957285662756)))) (node (node (node (node (lf 872488965) (lf 1949806) (lf 872488965) (lf 872488965)) (lf 1450033) (lf 9371954918370892693662) (lf 3441023)) (node (lf 927837191354318991) (lf 8389042205) (lf 137455329886418) (lf 1035935129564659776)) (node (lf 120409073885339) (lf 745551) (lf 8658083965) (lf 9150368772665060474908)) (node (lf 1368103) (lf 16711868569) (lf 3547567) (lf 7231817308207136849932))) (node (node (node (lf 13221601413) (lf 120959567364166) (lf 13221601413) (lf 13221601413)) (lf 64324987297813) (lf 15369789637) (lf 126456924602470)) (node (lf 14161191059) (lf 12819226783) (lf 16980549813) (lf 1117015865977405536)) (node (lf 6241361941) (lf 13893165199) (lf 141304358969569) (lf 8412670146501176623132)) (node (lf 10920724719606218145800) (lf 6241869851) (lf 3342673) (lf 130851279847436))) (node (node (lf 40134926082057) (lf 3825639449) (lf 16980418733) (lf 954870333855924252)) (node (lf 6641530511650192507012) (lf 1630403) (lf 17114833147) (lf 1008892088102420508)) (node (lf 105014032031887) (lf 12544308438262509879364) (lf 3383707) (lf 7084324430306089467934)) (node (lf 12483657890) (lf 53332555767837) (lf 3318163) (lf 120956211920916))) (node (node (lf 1155085) (lf 9150449853405299277976) (lf 139654017630414) (lf 900827139535339566)) (node (lf 1253401) (lf 98531217785703672605851654) (lf 16980549853) (lf 9297870667660967264284)) (node (lf 55528894308389) (lf 1540278906820018198) (lf 3490073) (lf 1114120)) (node (lf 11611185293) (lf 69825498701911) (lf 3228021) (lf 140748495257636))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 120959433146436) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12819243183) (lf 105784551419033653416149022) (lf 3449251)) (node (lf 85771571798148) (lf 137451705688218) (lf 909361) (lf 954870335466537012)) (node (lf 10268893321) (lf 8486466157489704943750) (lf 14093889002892771967038) (lf 7822176177757792567324)) (node (lf 88255274414894044227608580) (lf 14430036119) (lf 3309861) (lf 120955406614536))) (node (node (node (lf 2483134469) (lf 108863462883376) (lf 2483134469) (lf 2483134469)) (lf 106114751783085) (lf 1585337444088922204) (lf 107213659177000)) (node (lf 97316510998665) (lf 8523341883) (lf 8121131061) (lf 963880284506996808)) (node (lf 981886983952629915) (lf 14631420098) (lf 8658083905) (lf 8412553052910864777244)) (node (lf 15503532199) (lf 14295834777) (lf 3293509) (lf 120955675049996))) (node (node (node (lf 4764803079) (lf 130856648556636) (lf 4764803079) (lf 4764803079)) (lf 134152768102564) (lf 1099004218327990436) (lf 878300893584719896)) (node (lf 29139004497941) (lf 141300197744817) (lf 206716776947828) (lf 1135033563021803622)) (node (lf 121506572181645) (lf 184724396556360) (lf 141304224555201) (lf 9371909845535072895004)) (node (lf 101716168319113) (lf 14832853147) (lf 3473751) (lf 1163278))) (node (node (lf 92919001391241) (lf 8120639529) (lf 16913301676) (lf 1144021518205829148)) (node (lf 7822230220957885309060) (lf 11953940565910847266882) (lf 16846119099) (lf 900812294115098664)) (node (lf 999903581552459918) (lf 121510330785941) (lf 3178765) (lf 7379508371979579588652)) (node (lf 3288702989) (lf 12839492372788973043740) (lf 3457381) (lf 122055723565076)))) (node (node (node (node (lf 1597573) (lf 140750642741316) (lf 1597573) (lf 1597573)) (lf 11745419407) (lf 140202833862815) (lf 3187075)) (node (lf 1171471) (lf 8389140539) (lf 1007715) (lf 900827140340645946)) (node (lf 12416393353) (lf 4899528713) (lf 141304358887615) (lf 9371702679952213475356)) (node (lf 125905692598437) (lf 16711868629) (lf 3457327) (lf 5682263784414951669772))) (node (node (node (lf 4630814725) (lf 130853695766576) (lf 4630814725) (lf 4630814725)) (lf 106114751766697) (lf 15504023779) (lf 107214867136570)) (node (lf 96766755192972) (lf 12953575611) (lf 112434676557187076642734132) (lf 1117002671837872200)) (node (lf 15944730714125) (lf 909391) (lf 8658067521) (lf 7822320292945868685340)) (node (lf 22542605918217) (lf 16711753881) (lf 3227975) (lf 7231862344203410636812))) (node (node (lf 11208302727) (lf 1564857) (lf 1612349146650951718) (lf 1135014318682636312)) (node (lf 99516071190675) (lf 140750441922744) (lf 17249018101) (lf 711654512695427100)) (node (lf 120956816359564) (lf 14295916691) (lf 1157564759124213952) (lf 9371954881531346681884)) (node (lf 792726454291169416) (lf 14698569883) (lf 3195229) (lf 120955809267726))) (node (node (lf 6198790635083801870468) (lf 12416622745) (lf 8523735143) (lf 878307491728326696)) (node (lf 10671562903) (lf 954873085387358340) (lf 14020102025499227619420) (lf 6862900449926877265948)) (node (lf 15235063971) (lf 16443416773) (lf 3326221) (lf 78074452492296)) (node (lf 1450157) (lf 1135030266232520916) (lf 3457383) (lf 140747824168986)))) (node (node (node (node (lf 1597587) (lf 1818718) (lf 1597587) (lf 1597587)) (lf 131403384938639) (lf 8265145767599913156766) (lf 3359103)) (node (lf 96217938927759) (lf 4362510365) (lf 2007251) (lf 963877535526600768)) (node (lf 85232590957988797898440714) (lf 13490512009) (lf 1148555359906676926) (lf 7895990175650529263644)) (node (lf 8412490009117514285188) (lf 15101255833) (lf 3522871) (lf 8117234002149041668108))) (node (node (node (lf 13221568645) (lf 122058944790596) (lf 13221568645) (lf 13221568645)) (lf 797232803100295312) (lf 1876069) (lf 117660831580246)) (node (lf 10109185061857406386195) (lf 12819325103) (lf 16712114357) (lf 1135023667417153620)) (node (lf 6241361947) (lf 6375989263) (lf 141304359002361) (lf 9298059818845317169180)) (node (lf 10920724719606218145828) (lf 6376104027) (lf 3211601) (lf 108861046964236))) (node (node (lf 13355901063) (lf 1564823) (lf 130857387704486) (lf 878304192388087836)) (node (lf 99516071190661) (lf 565315) (lf 8523849851) (lf 837755302262030364)) (node (lf 52228882882575) (lf 51132995625029) (lf 3195139) (lf 9298275991627431346204)) (node (lf 102266259734690) (lf 53332555817045) (lf 3162463) (lf 84672327663636))) (node (node (lf 106507) (lf 16711688377) (lf 69826438291503) (lf 878300894926897196)) (node (lf 10671546503) (lf 1630279) (lf 17249050869) (lf 8264852999531353325596)) (node (lf 55528088969251) (lf 9003002017000365523092) (lf 3326223) (lf 107761266884616)) (node (lf 97318390243469) (lf 1135030266232471708) (lf 3482023) (lf 122056797306916)))) (node (node (node (node (lf 1409359877) (lf 2097280) (lf 1409359877) (lf 1409359877)) (lf 3288719401) (lf 1843297) (lf 3473791)) (node (lf 927837191354310790) (lf 1564735) (lf 2007157) (lf 1116999922857476160)) (node (lf 102815008776339) (lf 12175328519692063621130) (lf 70927023841377) (lf 9297942725255005323292)) (node (lf 3154452519) (lf 15101239497) (lf 3178821) (lf 8117261023746805940236))) (node (node (node (lf 11074183301) (lf 122059079008326) (lf 11074183301) (lf 11074183301)) (lf 11363716797751741415444) (lf 15369789605) (lf 136352529252472)) (node (lf 14161240211) (lf 17114325167) (lf 16443547861) (lf 1135030264486920288)) (node (lf 6241361933) (lf 16040845519) (lf 141304358969537) (lf 9150539909450900865052)) (node (lf 10920724719606218129416) (lf 6376087579) (lf 3391829) (lf 140746884644876))) (node (node (lf 9740205143286557491204) (lf 8120639541) (lf 2064612) (lf 963877533110681628)) (node (lf 7822122132367603810436) (lf 1728707) (lf 16980599003) (lf 1026906486611935260)) (node (lf 122606218076303) (lf 12544308438262509764628) (lf 3178761) (lf 7379472340983537303592)) (node (lf 12483674274) (lf 68725987057693) (lf 3440993) (lf 1212436))) (node (node (lf 1206980094170578948) (lf 1531963) (lf 139654017630382) (lf 1135014320159031342)) (node (lf 1261038683667218452) (lf 8486466157489772093634) (lf 1153060609606975708) (lf 9371657643955939688476)) (node (lf 55528894341157) (lf 14967038163) (lf 3522841) (lf 130851011411976)) (node (lf 1433647) (lf 53332690001951) (lf 3252619) (lf 107763951239216))))))
set_option maxRecDepth 524288 in
private def p14081 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbf40ff84490901249621b82ea91f30b6c19348f183de118a476c44511d916be0f281b3124a23e2073c2fd0b5e103a070c0e700160382462c8c911e22312498c1ff125f07bc0ec485d800a2172496c43d088224ae47a83268bd70f3c24e4579842a17c221cc5eb0af210e2494c45f11df13f427a88f511de1272493c1f908c5249647888c8924704ec1ad85e29243010c2228904923f07d4044491d89f6117a48dc35b05d12466275845e922f010c22282f48aa3154c2a884dd0a2d0aee15d84e50a2d14de29b84fe922b0dc417a4913886e118a1b7c36306de1272486c56f00fd23ae0bd82ea90ab00dc18a805111d60bc41778073087a21541c883048bbb0adc143411d823a0f3c1e885dd03b90bfe01b837105fd23ee25d84fe91d70c54028807091d3143420a48df89ce23a207bc25901e603dc00d48a78ae20242452c255039921d60f688fa90cf0cfc433461586e20bba17fc31905dd09fe1c182fe822f238c22b81ff04fe024c2c181168c27243417546118416120a307c00d03b117fe00e807e8baf0efc2eb45fd808a02422fdc33b060117de02280928bcf0cf402a809e8007055403d8003012117960e181c904b1178e03b88a48ab300a42ac45d7804a229a08ac34311d501ee03d81148afb04bc2be459d867221d2174c2d705d10b9e16b82e685d70b5c175411780f6045a17ec2d905f9025603c8094812301e404842fb85b20bea03fc07700fd020e03b80828b370d0c46f457f8b3a15fa2bbc59b0aed001e30880068b93178c2e445b18bee179a05bc615016d165630a86128af318542f244af8bfe12ba18fc60f063d155630785548aaf183c2eb44af8bfa12ba249c5fb09250c7e2d8831e849b165412640b78af202da003c557000d15562aa8006881f0cd403c840e922300dc17848bb855622ea179c2db05e50c1e16e830685ff0b7417f435385be0d4a177c2db05dd0c1616e830486030b74180443585c210d2176c2db05d90bd616d82f485e30b6c178437585b60dd22f8c1f308ad141e16d85068bb717c42ed48a780ee04bc05a88a70105243e0f58456921b16842b0490b83d6065a484c33b064d23d61e288f4920f0b741898374886310c400d490585b60da417a490383d6082422b49018686083424048c78686231a47fc03705b60da418c82ee91fb13840ee45658b36159247dc20b03b123e602388c491ef09ac13a80dc82b7056c12c48f587861272369c14d0da5165e126859d0b2d23ce13982ca91e315842b4c6110ad123be16f832691db0b6c02182f08ba317442f885a489c7138c28a48eb8a1e086424148e5856623940b448e985720a1a473c21510ad1e6e473813f026e1e6a473c7a702661fa2472c2530595238e0f8860782da07722f6c6070bd923861a6849c81cb00e40a080bb01c9171630385c491bf085424148cd8a1a233246ec26b0595236e1e58326824f0f3409348d98a1a120a467c03b119d235e170849c91ab0f0419348d382da075a468c275059515be2cd856e919f07c404645cf8c22173a466c4290835232e02580b29193007404048c7841a026a462c01d00c1230e0b681de918300dc03a48bf82da065a452c029114922f6005808c86eb01041ba82ee883b068442742f380860bca20cc41d064610622c9c2bb0b2522ee26b851d08e6140a45cc0d3116f09bc12445b38b660c7a45ac5a10b6d22ce01488b1810222be1a3856f0b3616f244bc0810ad601842b1c5ff0ac5185e44b86168c33186430b48ad84f6135208ac3bf02aa0452455c8a3010122a62b985a18c221682453c1150b02159a452c07f05d2228e2b7859b0b5116be2d785ff0ae9228608580708b3318642cc489f834e11621b0c3610939227613d87dc857f0afc24045c1894a216c26588970b811e7e09e879e8b7f18542df489b9126040244cc26b097a092244bc6190c01224613388908b1b17dc2c646058c0e181244ac4b909fd224e2ad860a912306f4265888f8b1a17dc304459184d609220b3c5910c05058e0b1825702cd223625e84fe8bdf0ad416945c78b8e17dc2f7488b8966221412884d4911312dc13884d4910f21fc2bd4885885e11622c8c6150b21164e27285148abb15742c9824c8b17181c2c545e98c3217a2430c0ff049a21842bd47dd896213522fac5f70be915f609a87dc8ab7156c2be488389ca1272440c10b00e921fe30c85c08a271374289445782da0762092c3c702490b560d4843308ad0b4616a824f05a121f605d812490f7150443cc2b50a2921de01c8086858f0b24163825890eb0e0c18045a383fa00ec044458f8bfe168a283c03d05e10c0e16e8302840700f404441f783ee02220e9c2ab0a0e080c30f85f70b1d073e0e7825103a521ce21784568ab302042b585590b460baa438c26b059d21be2b6886d8be217422eec1730939161e2ee858690d70f2424e486983ea1192433c3cd064d21960d6885d804e2174040c0770101218e0238060812701e404945f98412026a2e1c37b0926170c30a85f88b57183c2d548618c32164a207c04901250b0616084dd081d217e2b385718c1e15c22c0c60f0b01160e2c186110ae521760c185858ad617fc2c245e18bc6178242dc34906f5103e20785390a29216615d84e5050d215e1a1809e88f311e40d5845a90ab069c22b4853871203c41d94851810a053a427c42d0899) (ReplayFast.packedGroup 6 0x278e15a848293c3103c23885d0935f26bc40e49df8a1a18424c0c2090bcd24962d08924886b114421a490b80a20c120e2c1c51215143e09f878683d707ac0ee40578676154c2a784d30a1e015c180898106050d861b58360807f00fc12c40c5818a017a4eec15b0bcd276e1e3812a917f185c281488f86160c443c2484984d609622aac37902a2101a289c53b0a250d9606c8249097a0fda05ec365017910e60ff847e885b0fbc1c7854a8707204c120c02d0fbd02f605e837e83e301541c18306838f00ec0f888be818b03142aa41c1885a10e4226403f848200fa0ddc88f0991040e44781ba81f7071c0e082588173040c05c80fa823f026c19083410036077c04c80f381e6047a3c0c035038e1e020cac01503291f5e286859a828f051c467478184820652319c0bb0282037a08fc2b9023e05922bec57d0fad0e1616e831b0c6505862428848820b1e04212877880a7014c0b083850172041407d413b902604ec3ef49d9861620424ebc33312e923661a0820d11b1275610481da93a70f941f4831d05ca0d1a2f5c3d10bd517760ee85dd03b127461a0809e939f13041234495892a126422349cd846e08e40e8c27303a1272e2318447097211924d1c1dd0c0e24da45ac2eb116a26d24c1c3111305267e29489a292470b5c49145d1866a1742153c2a7133d25f619d897c8997097c265437f87920dfa4e4c03d05dd271e25e88b8928f0f1c48441438286251a4e2c33905ba2352203c3b7080d0afe15f847c93870c5c44045e385ae178a4e0c03d011926fe18a8910937b0f144ac42fd86560c3c17e49bb876e21ba4dcc339064d26de067801a936b0cb4210834691af0b7c46b491583fa119a020c0411229264e1f1832d10da264a46fc037062a0bba090c12111bd26ce05d8122936311ec19349af8416243a45bc3ff10b5036626180d9116d26b60d18471109d26ae25189a984ce13224d3c2670999266e153899a934b03ac07f49a3894213224d0c4bd048d1616069814889af135c28241858b0a06124cfc4db0a09267621b89449337136c20085048c1f0acc167427184e212dc1234591866a183a06dc4c301b616424ccc6390035228601988a0915b12cc4564987828a02324a0c027128126061c3845304b10cde19b8986848b09bc122427f867209fa4a4c379060d105e0f684169267004416a8302921700d4485490d80a20c0a08bc1f1022d233619f88cc90c30d0c02a84510605024619a80908c0f07cc303460f809215c42d589330125105e05182090c1e022217dc02306220ba2048c5ab0ae2012417d809106f2105a17ec04705f917561f2890d0ba9167616e83130b39216e076885a86bf0f6c255835e80af015c4a4427980ce09e408842a98006159a074c311008a0cc42b3856b0ae2158c049809100c2260407482a9033e099443049978266000a17ac03d05e9265600a800d01c5264e2dd8346915f22bc03f499180aa0cf4180498f86260bb211fc311068d059e0b3823e931b08c4168403f807e038c00a819893170cd417d498986620d1a4c3c1550bf91b7e0f480828db31b6436d82e50dbd26160fc84648aef01142bb806087130e2418d83b09307008c30989818622008c02f497f805202022c0c3310125084e108821304b1000e2c08571066e000a4a2c029128903d607a801a92fb114418344f991ea13e41b583f69237129c48d48ab805222ac174497b808a01822acc2d70ab1025605a8131012a01ee2c1807a882f054420b486f827625dc43783e292f315ac2b4858f0b6e0ba41a38355083e0fda2e8c04905f90bee02482fa87cf17441f34977804a04ec03f4823890e208a4bac04705f525ce014807e80e301c403980ef0bc921ee25184c6881b1374206887a89bf137c1934955808225524b8c30b068d132e25384ca92df015419e809a92db135c2814287897a1384143824f056e17c4123451589ba14521e0c3c1067e0c9a4b5c8f509ea0fba474c347035e03ac47448a9885622a24b0c4eb08c923a621084250be507de01d81f68be7122c2f985ed0b8a1134248837a86b3011c1db8358914f00e40a3808c90fb0f340a0887c8b7b0cfc4744577914e157a126c8a70b6902de2bb85bc800f001c05b824c915313ec1f745a791520baa0c1c4c112c1043608680de800b0bac2d385a90b0e15940c1800500c125a6278846492cf13ac233496589c20a1a4b1c42f0939170e1e583c912b10ee6024833501210d661dd83b900460c3417d805f01d60ba417582fb05fa0d6421685c292c3064c123495f8a1a11f24aac37112a9257602882dd062e16724a8c03112a1246e12f84c8805b00b448d495b87a20f3c4acc43d088212724abc36912ab0c4c177495383da02324a8c0a7129b07b404441098212037a2fcc04b0bf1043e01b82db12220bbc21e894d06dd041e087810704b1253e10b821904b125361e883268bf302942fc415d88560fba0adc15d02b51856020861492130b744844881806622024a5c03500e201d40e280ae9293016412c4947817600cc1b6810b01bd0dfe1bf835290bf024442f807e921705b44854927888a249a4a2c8a300fd250e0fa808c92830794040443582e610d249fc273039924f610281d8812b0cdc0aa80949147228c175493b88ca0c9c49cc4eb076a0f9a097c0b5025e01ea49bc173088d24d627d84649267)) (q (ReplayFast.packedGroup 6 0x63413c808887631b7436784010dc50a9e2638617054d0bd64828205125a0acc17a4123925a0acc4828205025a048c17ac9b3038b230c12241238132048c168842b026d048e096892d0566241410280d904de048c4d981c50f36258c1fb423d85ea060c4e041c5825a03640e283f7040a24b41598123136604da0e2c12d04de049e46789a08247026449682b3120a1e5c102826f049212dc1228111006a125c06c812300d2018c13c83b1024e214c2f380af04de092426081c70489049e096823d048a049c0678131011a062c00d8321064a106a091c24504de044401a812d010e04b40e28123002a077a1f0c76107c21d924b1c8c3134124b604c826f0595241604c826f10b70ac416540d784de035c00d8245006a0442067c26f019e24b228dc51b0e9d1e3e137878e84871eac235880a838b04b411e81308173100c42d409984de02e40f78098817302e4260824304de071205cc26f040a02e4123484992160c0419d82d4906715241fb47378f5604cc3f545c184ce03b420185c08e671cbc39b83db0e6504de3f5813710251e7e4478905061e20ca3cbc2b510911e3e06981108afb053c4ed8148826315f4098878f026e1e5a098c1310f3d15f609c857c925b092424b80c0921f1c9439485230e590816157826f05960abc4248171040a24ba482c88f0f051d161ed8846838b071408846f58dea24143a284030e9d241620083ff0e8d1bd637b86f507fa1bfa221c2670b81035e06b89b6887f0edc210886e879f00f448241f383e6181c0b6846308ca110c21f88fd09c2235c24e83cf064d228e01188a3119121d60068874814300c4050808892070cc42cf858f0ae216ac2dc83b913160ffc1a3447f8b2611fa47ac3db05cd23ae10581da84db0634136486f86b621ba414c12d1285061e0d2821a83030d0c1934001830e00040c044e789ce177224dc7f9105206cc3c34499893612641e948d58bea187a466c17d0ff1232e12a824f039515de0aa857690af178c4a2856907e2215a05bc3b9016e25c242bc5b712e1160e19f88f8825f04bc2c1833687e3159c2d5857107e104ae00a812a8433086442b426d84da2682457c28503bd22a60fa80b10405225e059896e90c700840d9886290ff00dc18a805100e907ae0d987f8823f0b6c08f40b982da07aa026c04d01711f86133899e8f5f0b6c4964795879a057c466424d86620114126823e81cf0124286833f090611f40ff844901cd10ce10a815f0865143e185850e8ee3008c2b1858f11d625ea2efc47d057e138a2e5c36305dd0bb61aa82ec8b6705140fd89c0818b007c06245ad92b2141a2bfc4fb10d115ee19f84808adf0f3416e89b88aa300e44a144af8ae616b44f0427f8b3a09fc004805910e60bc2249c33f13bd0f2e044800d0bb90f261e483cb067e1434232846308fa13dc4b14433809627420d4c1a908661162235c065065104d609d87aa80ff04d403f444b856a0abc27443fb80aa0cf418143d9866217da1ebc421137502761a18857119602721bdc029128a0204096897886970dc44e4433386160ca217fc2ff02950b1e0f781dc84cb0c441944025804a22ba041c4c1093901de163855080db105c032877d0106030c3d5806d003a01dc187804706660b6444b80810ace15ac2b485ab0ac616dc17e89d700be0d1c23580eb04ca0c7c07f834b07f615ec43f837a87771114020436582e627ba041c417010508f613783648107240c3fc8083047a07a43d5423d8f560c3c010804706660b6403b8081112e159c2b585690ade06d424285ab0ac616dc17e89d700be0d1c225846b01d616cc1a583fb06f6172c2e485c50afe182c2ef80ff099a109c1ec83bb07ae124c11e88f5095d1b7e1b484fb1152117c1e189bc8cf7181443d408380ca1dac013806501061dc233bc34111a9020e0f481c311e205ac21b8082836f099c0db45f983de2752276c13300e3009c36f406580ca082418c807080cb019440541858cee05f433d402b830a1e5401587ae830b009c01287e0810704e411d818501050726185884083870824497411f85c2272a052c4210f5101964a880650f5502664e789a108c101b6104806c80cb0824032806d921e13b2032c5f90412243c02580a5013227ac17189ed0392070c032806d023e05cc4f488f113df111c26084bf132927a61a081510fbe205c2eb89e893db082402580a5013207bc4ea892f057200340b8810700dd27ae104807093d3056c3f540718096029404c81ef13aa076415c800d00e1270e02889c286530ca44788437128a04e43ef49e785d610dc23047678ebe05f43b34971865625c247ec8fd0bb9274e25884fe8b8f07bc2324329865200a42e3499d84e20eca2e3c0810ad6163c4b3450f805202042b5858f05d615a42db85670b5615c445583f1131103a6464802901d10ca6276850f133a0784014812d027e071421b8443087e0bac2c785b90652204a287c5c70f8e13b40f080290be207fc4788437088610fc175859f0b1e15c42dc812d066217dc194850e89db07a43fc43e989da0fa24cec99d0389259e17588f5886e23c22e3c99d11e10fc64f085c686cf259c4e9432991ea119427a849d11ae0d9c19383f10652107c1a349e583fe06b411a4287817a1272070c0e1050e077400a800d01bd10e622484388b8f17444c583b9081e068c42785c7116d) (q (ReplayFast.packedGroup 6 0xd0446d435381d609a444d84c886930da44c7430d884a0fa2181c023062222d2180c33f08f90bd6004800b07020d4c191830085e70d841bf42d384e20bc2166c2e1086104ae18c803705de043c1b1891106462564142812b115d06fe3ed81390f4906ee0dd81be82a715140a9422f84e608bc16540cd8562089c16540c9819a032432342bd8ca219540be8660835711f40d58482855b111423142a7804e07a4040429f83521164170801a850313ec4c24279878a0fd2129c31708a224320b4c253049e05a2138c5c30b05083e27884f711ad00161888023000905c60b8820f03b109260fa8343042a07640ed80110032027c0908326848f068c23b884e848b03ac134819f0b2e1834265423d88420edc4c94205867e16442cf42038a02120a0fcc1ef1269075e18785ae828323f423240f58282154203dc07b066d0246185859f0b1e02442dc841f12e1013607a804c83a7169c20741cb862201143b885750b01071e011861312f507160fa875e80b301642298302838307d40ec41b9890e070417e418d886e2472050c1f5014103fe06380ff1126246a0c4c2af0a8e0b3a0a9c27709a903de15e80f68173100c15680b909ae172431040f98a760b3207ac0f901e90406075834901960df44438100824f233c222891707da2452091c45f022307e4223410383f6118a06cc3b70842175206bc3a5073e154a069c0a30405033e16d82e1088d02a616f82db07e60dda04cc4e911ad0236158822d05a50226046808907be0f6c383408d8ec61d941ee870c81130f84384403b813209bc01d82550595019e315821f0c4d018e32d801a8077071401d8585024624b4159829f120a1e5c04c820501b209bc03189a102ea02240548067091a0234067851901ae040c06981270df61d643a8840103220442093c0d901ae1234081808d094a1bcc3a1873d1336064430e87070c0a269a06bc73b094a1d2a069c6db094a1b82054c54505a1019e04c8063011222640e2803b0b0a048c49682b30f2e081403380a9021602ca067c09905a102a636e83b1038e1b5a044c54705a1019e09181c50076161404c874b00ce14641684067824624b415981c5007616143cb8205120a018c04c872904de268446986fb0eb2100413789a102ea09b408881ca80c703641028797125a0acc09181c50076161413781270306018c05480670e4e1be43aa873d0ea21d2420080cf0311019e0548063038a00ec2c28123125a0acc3cb820501b20234033890f01a6022428d874a80cf036409181c5007616140548067011b128c256873e80cf036410280990f2e24b414f82b30246071401d8585024e018c482826f0306019c05481b9031a036406b8153011a074c37d408d81b2075c391808d0e81075e0e987290eae13644cd83db0c36165427741d3898e0624300872b0c32135a0a9c7590e861d6c26383db0c16178421340d781b20fdc06b86f50736074c0cf81d708021d643a184c704ce0f6c300855d02a61fa20ebc0d90de61bec37883db098e0b9430486030b6216fc1af835d0186124412281750875074e38784010dd5072e37081c783121b8a0dcc26f0e761c943a684ad037206360c681cc811b1cfc046870683731bdc3a58709011a1d3a069c75b01ae1d340c487568153018c13781270306071401d8585024624b415989050f2e026406c84b704e209241fb810b075e0e7417984190dea20dc3c488450e661b6418680a90bce20fa033c7150dda1c4c390871f0e361c6425684010a3e135c0c4861d0e3a171445b839d0e2d018e13781270306071401d8585024624b4159829f120a1e5c04c820501b20b4428c854901a6018c38a86ed0e421c7438d84ad00ce1c044d486010c32135c20183970e2d019e0c688cb00ce1b52031c26f01b20a7c0c180d303721d5439e87511176033c031408d89b202320dcc26f053e060c06984a9053e06e43ac86ff038e1c3c0cf8267135218042ae80ed072e1d1a0e3c18d1196019c37141b988e622ec30e861f0c0a17d4245821f10f61b8438580670165034e395875b0e3e1d4c3ab84db08e6034c281418b91aa122a0c4c523054d049e102890503b5034e33d861c819f1294255875680c7185c263403b807622e4069878f0982091401a81c68077018c04c80d905a200ec2a288328077018c4828123038a033c04c82d10a3200ec453812701b224b414f8797040a10ac1fb87250e9e09b426d8188824f018c06c826f083e049c1fb406384de018c4e3812683131d3c38c873b0e961c242528473117e26a2088c6fb0eb21c74385899b08e6067c10f861d03a6162c04781b900b602c2081c6ef0e5a1ca420085050c3a181443d89a70e4e064438140638132018c16840898a56147c3ac406380c6042c044408d833e099c4d486010b3218642ae828102a6135a044c26f120a02641028089039606240c681d6811324b4137806301b2071413c823d02460acc4828797013202240468419073a152a046c26f01b209e404640d78e9a1bf4200875a811b08f44678877048e09c424b80b10bce0e22044c3ab072e152443b80b10bce1e7c39787390e6a1c1437885c10e61018e10288e3048900ee137811100b6092425b849f048a00ec0ba8089011a021c0c5806301ae194c3318651033e131c133810284f3034c0a541c78112071a0e2c905040a0bd406981c48113) (ReplayFast.packedGroup 6 0x228206fc15300cd036e037806707d618d206ac06705c20c84477800f019a021c0378067064a005c06a86b50cba0eb421380df025204c206ac3f707420e7c0cf86ae819b03340be80db01aa18b431782910c510356033817d09760b7c17084e109390336033806f019a18d406a8100819b068c139822f019a089a0bec06f0c69040625d810082f312ec20c410185b60b7c1f6837681f3148429886c081db0b8416e810108a901be03382e10032003c16f8013002e024440f80f909ba01bc4cc8531093a12c431f406f80ce03e41608625081a18dc07682b5012214541fc84dd00de0b8416f849d0962110c31f40f98122207c03386430a42054c31f4091841e019a037c0670c4e01bc1578643041e019c40f8521113a18fa037c62702021164037827301f2019a037c2e106420b74114838880cf0d7403381bd0122003c009807300de065c11041678bd211bc20e406780ce09ac0bc82cb04ae00ec0d240cf894e059a033c09100ce0064007819902fa1fe2033c1c90122033c007801306ba01bc13a817905960ac403341c983920692110c3ab0aa507260bc82dd06be234412a8459105e221446882b50709069604881a3801e004c037835c82fb0244313862d02fa18ea080c00f00260c8400b82dd03560a7c23e40cf8c4e088c3184091812211940ea8641019e0402041c2e105be020a0c8c6490d061a7c34b825d0d2904060e48630819f02440d28179127e190422f818f032218a414d862c81230c840488483034e1904321862b0c7a147445d861d0bda18144d6863b033a18fc48d862d0137064426080ce8123024415a81bd0a220b2432040918c82017408085410a7e017428c83210026026c19282db0032003c00b862b133218fc2508293034e088431e84710346131c30086030bd216544d6844d089e123c1a287d31072024447a84ee85270b8419082dd07110886250805d0a320b6c28b82bb0c5e069c31e84c70c0217a44d6863b052618a40c78494834f0b8416e81a6820318ac320805d05c20b7c164850d0a1612742148631044201740bc83250032003c00980170aa6266408084b50c7a0fbc31a847107b620aa164c6310642040424082bb039109760658352844f006420d416784be059c48d4225856e181a0e4c28f0c5d06f60de805d0d4106de02e825d0d99067e16e888e833b0d640c7846482f30d74032817905ba0b8444f819d044a11920cec63d05b6003c19082dd0c561204238883903920ca44a687bc82f305e40cf863e832f003c009819c82f319040bc805d0c4e087426284a10a9a0e540cb4179833e05e431f419f801e004c1ae819d880201ca0bcc05d05921464313821d094226a4304858d02f2089c315819f032f224402d835c82f3189c00c800f05ba18a40bc87f9036e065c0ce81a1110a18f20bcc17502f205ec31689cf0c750e5617082dd033e068431584790c790d6617082db0805026615a8098866b107c248431d80a2212217cc26913490b9601482ea84a70cec12942cf807218ca0a9c4b102a5016619d8058855f0ad4289405d89d60172130c31d06b1039e19a80e6830b10ac216410f8632043a080c2e105ba227a02ec26100ba0b44080863f030a017412dc01904b50616080805d030a08b431f425b846207620c2c2d100b9040608083a100ba09dc12e83f707ea0b3c15a88d709660ea4251417f830a19cc336817f0cd5040602e8277103e097415782b5059d01760de881f05f20ec40de839d0d0601741d4869280bb06f41ca869707421a541fb82e50d3622b4218866f075a096c324805d02010f760aa87ea873b22241d842f98a5a1a62157c52d0d810986294881e84bb207c12e82608543037c0984099864a0abc04c42618a421474364425d8a02207c130839d07420f7415083e10d1a0fdc16e839507520eb435d86b10c9e0b9412e86c3115a222c33a82f90d8d0f8628e881e85f3017417c810087bb147435b439d8a3a149435f42a1864a12dc46b84e9055e21c2130c1bd103e147435041bd903e06f428083e0837b0e7423986cd103e0b8416f82dd095222b4259888b0cea220c363848b04c2088c0d08691072a0eb415086bb0c9e03ac2ae8589037a0ea41ee44a988e60fdc40f86c309160ea435882e507421ada252c1991199128e35986c505ca1ae21cec39d103d032616d82df09860dda063c0c90d0e031c326449188ee1494351448d89621062245c52f0a6a1afa1efc3df103d11de29a85270d8111ce297881e87630ec440f437d8032003c25c837c88b30c8415889e287ef0fdc225c489103d10ee35a85210d710fde1fb82db104906160c2817902f61a22218c6a1103e0b741d8888b0a5a1a7434c82f9072a1a5a1eec3dd0d61109e170832109c223bc4e9441b855e077a20cc4dd11ad01ae16d82dd00d60c6a201c4b3088d10061d7806e87ef07bc08f832103e5048e17082db11ae1374091846487eb0c9413b844b059d0fa61f486bd0a521afa1f4c52d0a621b22163c019058d0f7e1ef85270a661b2a1f0c5270a5e1b321efc6a30a421a7a1eec05d0c9d0ec61ce86a10a521a7a1cec5330a5e1b221cbc5710b5627821c4c89f0901069e0d3845a870b18f4237864286fb12f40cc435f8c62190414c862c83730c2c42b8972836312b40d885ab0371099e48985588377099c0dd435d85b60b743cf83848683)))) (q (q (ReplayFast.packedGroup 6 0x138c193403b861e218a00cc1d908ae24da00bc1eb1049003e00782db1015004e21080b6801f031c21b806f002606f428c832505c20b6c007801705ba01741ac84470076127c25f84c10aa6047c1d583930636038c0ae805b032200640338851013500660378013037a154c01d832502ba005c00783ab01c60c2400c81d50382026202ec07500760c240378013037a0174192815d086e019c17082db001e0b7c00b82dd0aa615341d5839300d60c6c02d84650326038c0418883024607f442880628107005c007819301c605d40378013037a1464033849f032221440378013037a14640548223037602e203ac067007601ac1d483af00de004c0de84d3099e0c2402e832502ba10dc17082db001e0b7c00b854f08ca220c0c1811103fa038c0a78063802e003c0718013064a04a4066813100ea02444a2879280bb01bc00981bd01ae00ea009c01306aa00ec184806700ba04b42f1806f08ca02143d5405d8026020c01d83a700de027c02e80c30a960b8400c800f05be005c06384bf00c6220c06e808703060772063c06f08bd030e1d28012813f004c037809f0d920e9401d409f898a00ec041801300de019c19282e105be005c16e83e9103e152c15a838d074e1aec327826901d61334306809f07e60db41b588830d22031c33a80cb04620214165857d06c20944285850908b623943638097034219fc1528596813f01bc009803b074e193c1c686bb0c16156c04f868d0192030c17c409f80de131401d8013071a1aec1d3864f01d6020c1f4881f0a960c2435f835500ce129c04f86650bc6031c33a80cb0462214404280c306e6033c1a988d70366142c05287b0819701bc23240c780ce01bc04184c507d2207c2a582b5046623ca04fc26901fd020e009839f007501d6063864501961952009c06f00ea01bc434801300760c2415a806f064a003c00b845f11ba020c1f7809f11a2038a04fc437026a25143dc879906b6053c32e40838a820b42009c06f00ce06dc041803b06120eac035842b0726036c22f8465086e21a405780130562035404cc135128a1eaa009c1b70a92019c0098321013e0acc06a88dd026a214404c40db85b60b74033831b014e03ba06ac00f002e237407140998cc6194432286670caa194c32f82ab0489020e03781b70a9601bc0db84cf00de020c13b80990595020e037807580ce08c4232406f81da01bc03a820f103e036c06a407581da01bc03a808281db083c07640ef86120b6c16e8243063503b601d83a901da01bc1ef40ed80ce00642a3898d03b208b4168409b81361954146868081370a5c144865680df00ec03382db05ba0c6c034806b00de137404d88d706fa1fe40bf8017001e05e407184fd01da0af406387de81db214403340db89620b8416f849d09c20b1c16840b98d161b2414e8662815319d4336829d0ca1024632882230cb10236139822f031e229203ac0db01f21b2a01dc2dd13b200ea031c325097e02a201dc03b0d52018c3498535103e01d4107854e80eb018c01d86a90d2614d440f82e105be01d4358855308be12cc441828f0d1d01d6031869300761aa429a808280c700ec354806300ea018c359803b0d521494041c20f103d01d629d8419103e12c429886ae80c7019c031822d0105018e03182b500ce003c00988d1059609cc03a88690165020e12d806680c700ec192832100c6105435380ed0d5a1acc35483fd064211f4237884a80c7018c07686ac80c71acc358805d0d520c94190844900c60e3c0c2847d0d4a11bc3a240638d62152c02e403b80c6020c357808d0d66148440f809104c609a412f86930c961a142a383a300761ac435280f101de1a9c05c866881231abc3598521103e019c04886930466151c13986b10942132430086191176216c33e40918d5e1acc290881f0586153426686010bd2024434784e10202026c342410181221a3c3598321052a19e40ea845d090619f435581a7048e1ab204dc2e105be0402048c28905161a141368678811b020c3578063011a150429c86930d620a64342809b08bd0236033881f0a661a4c11982730bdd020e031827b01061ac42a187dc8107018c275819d08bd018e33880630d5e020c358805d0a32152429e86930d66088c15180ed0d5a11bc0c5896c8107018c35780670032150c40f848d0d66149c3498277011a06240ef40638ce2006400780630d5624643588083103e14cc29086930d660ad443884a50d09020e28c853913561acc076860102ce1ab2031c063103e017429086b10d6601be25c841880c719c403786930a8e150435886b30fc2180430c88bb0cfa0ac4033822d0d62019c00c800f0026005c46882cb00ea09ac0598685053a1194042806280df01bc10786b080df0b0c26284eb0a9a0a3c34784e501060a6434240678122207c03780670c62054c299848d0c7d054e048881f00de18c42938642820312f424e40df89ba12c429b40d5866a11dc34c40cd801e005c150865c810f003c00b88f680df003c066808700de019c17082df01aa18d431184bb093a0c9400b84e109e604a43cd40db8a4a148435e40d581b6035440f85250c71036e033817d0976106432140d580de18d406a83f700ce0b6c16f801307d612ec1bb8419073e22840cf86b281ab140440f8521103e01bc03382db05be004c06d80d501be10ec25d8377073e) (q (ReplayFast.packedGroup 6 0x201c01388b101521084212801f0b3500ce0488805005e0cac3d58487116222ac2ac848906aa10dc230803300d20132019c00f02e2012c01980bb003605cc051821511ce076c0ad81190211028e40a8821084213dc2788287103101a60a680a300d20382051c79b029a1c42048c1e903c61e8a041c32b0eea1ddc3b480b30ef2078c185802f090e22c4026850f0efe0414210876d0f2a1dea014c32b0fe21e843f987f50052079c09f81b906161f044588091091210842cd87fd0a1a1fda036c7ff0912030a026c79b0da5004e1f382e68003016c018891f0002029c02d4001900a000403680b111fe20440368001002601340078049065602c401883c10106202405181fd119e229c4c3812d0fb61fac05a83bf022d028e00783c110121fcc0f181f5126a261c168880f0fd6058c16281550eb9020e04181fd126a112a041c00f06160f040fa8935130e1fac051802f0912118c041881a81471fdc3fe8155084602da009c1f5090e122423284fb10410006402801300da02c405c8811001e028c433806d0f8e02fc18488ed0a0e272440988170ff210dc1aa8371076e10840f187df027a08ec1f185d30b9a161c2b88001043e103a05fc00f00da219c05187c7102600ec2da85710772103c0a881ff0255028e40880bd001e219c409803b0b6e168407a82411015013603687c6802701b405880bf013601b440880b110261f1c405800f006207d44a1814b009a1fac0098817067e0c9c46d810b01460f241b28467111a23ec4ca401382aa004a026c00f0be205b43c08211042603dc02640bf80620bfc4a140bd8616202a051c4e703b901d61db842107c901b6050805b802a1df201dc9b5102d007e407850d1011005600a801f00422044195830f00761eac02d87c703d2232445885670ae216ac2c883b912ea0cfc1ff881680b70c3c40e805b0f8d00ee01d8075103a24040d481c280b712bc2b482a6808f02943d34015808e016c01d81fb007a254c06988a7079e1f1c09685b30fd610f43ef80b500f6205c23284f511fa256400a82f280b7011c007801f004200ec40881fb00da028c2328463078224d427a843700b6202a051c021061e207424283971016207c2cf84fb13cd01b605187c680c300842db85b50b7216842b182eb05d201840bb80c480b70c3c17581c70b3e06b4036859108f621e411a4047803e00ec408804700420c3c0fd80d300b6119423188130f8e03244da805f84e2205a02dc1fb01a600f44a9830f10261f1c40e805f136a121440b881f08c610f423284f100b5017e18783970b69016e4ac836f06fe02f405f814a808f007c010817500760874408832b061e07ec023846908ca118c25c8437088e10bc48088130f8e03241a389b5084a032c0664047807607ec02d831b003e00840ba8811008e0cac1878813019e1f1c40e880b01aa0d1c1cb841f0abe167c030805f05d60ba40d680fd02f60d544ce876681ab01e419582d90b6e16d42dc85a10ae216ac2b1840f05fa098423a831e819f00ec03a881c819b2024073880e8193003c023830f0b6a16e42c8806d0ac60c8c19f89b109ba01840d680c881970084023832b061e0bac4c1859f0b52163c2d585650b720bf44ba88e900c1032611a853b10f1007e01d87f9124e007a051c417007501b602385710b56160421c82fc803f202c00f803b10221fe43d58041866601d44d7401f807620440fd8041003e1fe40fb80a300da202a061c935101d01b618787c700da20742428281103d020e21b890305d5010601d8811008207dc051830f10161f1c01185f111e207fc21b81d280db118c21b82eb040a240c40b40418fea1fcc1958023043a011c18788f1086e260c175859f0b52163c2b885ab0aca16e417e897500c226d411f80eb034210942f9806d13c21f0201dc8050076010424486df103d00ee0418811007615842d081d70042010418780c30f4a0bac063c437091224743d640c381062044020803b0ac21684010830f0912030c2bf880e8187027c1754083900a20440208083018624843fc40c3861e1eac40581e71146122404fc437123a207a041c0410912207c3fc81fd1269007e011801f0fe6051c3ed40419022020c020880503ae1eaa020c8050106027c40980b90082007400f87a107761e42020c81106560c3c3fc87ab088a245c47681e71162232402083550912107c210856d026a0e3422f881f102e21b449c85bc8173121c40e409f8106204404d80c3100a027c05c40c3900a20440418047061e1eac061880a8173011c18788070f4e200403381e71146075c05c40c380ce079c45180b98ace23140d888aa8153121c40640839022026c0418813100a027e187803b0abe158c2d585b909120bf44da881f0892205c28683008107027c04d80a910220c3c02d87f90b46233c48b80b1025a0d54041823d102d02a63fa81fd0559027e04d881100b6027c18d8813100a05d402d81cf061e00ec0d9855f0ac61b9c2d585b9091202c417e89b5103e0d0c224895f102d027e4098805001e016c40587f90b4607f424480b108c6207c0c0843707920c0c40b409b903a026624388048123208c3fd4087877a1faa041c00f03fa245c22281270086160c1a0891507920dbc446816f033501d6036881080df0b540e1406b89f611940f0818d06f5019e0f3897e80c712fc470405d801e) (ReplayFast.packedGroup 6 0x19401f4059886e256402c81b3104902460f4833b004223242b5858f05d610dc21a8928810b20dc038c9590691012e0198311105a07944518437123a012a032c033008d016642e88c480131fe40048812807f0214000400980e20024210832d0f5600fc0008003015601640e780910622202c402895503660192048c02711620794402405984ca1f1c405833b062625543ef80c107ae028c17640098f5600fc02c8009100a1f1c0d981e5008a0d144624009807e000c02c80ad0f5600040e780970122002440b4091906e209424481b3012220ea04bc311124620143e381e501d1024621486e880b3016421288170926207a02cc20b00021eac01f800301560244184805903de026c05e4091804e082c194833b000612042298091116207844e6409186621f3400487d0807f00fc038c0030ef900fe00087ab007e02141db8421065a01c42ec85db0ad216ec4bb823f0fbe2554405403f80021eac01f8085842a000c44b403f807e109440b88d9103d00fe19d820d0906179c01388170822057c20988f90f3601fc4c8856d0ad20c2443685b7101600fc4a2407180aa083446380970bcd019609a807080c30cec30881ef11d623c4051885880131674189800905a5015e02d883c80a7016c3c2403f83de030a003c31105ae00840228079084226d412685b70b7201840ab81590b42158c17d82eb12f60d5c0da81af02ee001a001c7f90006028401f404b8912213201fc00112ba1eac001800100ae012c0328343010a25040f285670aae0c5c12985fb00b20e1c3f5881700a6204c01f836b012202740a881650bae093c3ef81cd138502760258065013a08644a7810709a20eca048c42b0895014e196804b062e17ec1bc842100a5023618489b4810b000c033c0651009015e00180b70866000402580650f56204c402881712820cb42108567062e155c2fd837900a5011e19d81f9017d000e3e3800100ce251c023803302c600c4484895100a2205c001841f0846207c18b8253126a247427d809100ae02140468072800700c44a387eb12a22014019881707ba000c2da8909067626242448309103e243449a84510856024404286e4800720a4001406780ce0b8c000804712120cec028895d062e094c2fd8351018a02a41e9802f08bd03164a8880506a20f4424e84890192207a033c06711fe202a033c0470002202c48480c500620c541a58066819313dc43440c592b626fa023c7c7008e00cc3d58001008e251c3fc881701831fac39b82a909d9011e3e3800112ba1fe4000804710260cc43d5833b00a20a9c18b85670bf6155c1bc881708420edc43784050fbe14044508611015d011e000833b00a20c5c2fd804703d2202c02883170bf6237c4df80c1072210dc0b5886510fd011e3d287a9008e237c4aa810f071604d40a7816307ba1bda060c051062e17ec1c08387067600dc4aa810f0182006a061c43706cd02fe0f788eb0b26184205ec20b03de08e205dc05b0f6d02e619f83c9004902de1e3800e816702c404540978686054404b8203081101fe03f87ea81531254053c49907a6125c22340a392b6009204fc1eb0f65026e0e882368083082c0f788f103b2119449a84b9035205cc0204091885613e2020c20b11d6010423f40838faa12143e940538b36014c4734071829e1b42036c87512a501ae0b685f10c0e046c14180698036013c10d405f83ea017c4a140678296250a02fc00d028100e60198788805300e4014405b85ee0002029c1510a02102a026c0330f75012617584370205010619f802f067e21ac01240298162247a00fc2cf01ca09bc4d0401583ea118a000c81100b6007c0008015063223fc3d580370c2a0bbc4888355097e0d8c21e81ef08ca204c3ef8135093a25dc278856d103e21b418640158052026c00f80150efa0c6447f80371026185417789110fbe0d541eb805e801f003c0c0403f801e24aa017c00f09bd00ae007893a804b003c193401b801e006a00fc80b003e00540148041004a026c015803f005e1f642bc813903721f0a01fc02b005e15e402687c2805f0c2c0f38489013e1562015c06b0056200409f81b90af21f0a015c30b03ce019c24485591156143c2b4843706aa16dc40987c7103e00ec1a1811500a6143408580fb035600fa012c30b06561dd40f38487115622cc03385590efe0fc42bc876c803f000400a801f005e01a43d287770fe606fc01587db00ca01c43e285670ad215c42d5840f03fe02f4195804910be12bc01285d1131620341ff84490af62022034c069005f202c00f80010f5601ac185802f100901ae09d830b12e615ac2c78382803f202c00f806980520c2c235805a809b06e409981430fd500ce00783c0805300043d5401f8002007c01480bd1016003c0f0832b0f5625fc45988ab0ad6163c03582e507e200bc3e188310cee108c401402f865601ac2254029803e000405e806d0052024413387aa80531fc43d087f303ce0c2c133401f800200cc05e802903c20cac00f802f0f4a1ffc40387c5004e020445880a90842159c2c8833f101100be0f0804d0f55007e0f080290656007c014802f0f5620140f080810ad216dc24384891026207401d87d7103d00ce0008029002a02f404880330f56202c026c027010215ac2c7832b116222ac17283f10f8d00ce0418091065600cc00fc7a50ffe))) (q (ReplayFast.packedGroup 6 0xc45380068027023c0068005001e02bc00481fd0002257401a88050fbe205c4098201130e02543f5400f8012168c3d5400d800a25443d540098012026400b400980062074008808f001e0014000805100121214194881f06120d140f7895d102e24d440983b710de1f7c440810b001a0d94231400f811e000c00480050f56254400a8003001e207a006c005062e000c0f7892f040e17942318387001a242a008c80b0013000c000881d0132001418a8911088210f442a88df00a200dc0f7801b001a12744858391118208ac00484e10b8d003616a893d10e5001600180050f16121c0064005802e121c002400d8efa00164028005003a0002002c7c7001a0094002801103f6229c3ef81fb00460c4400c814503f222f409281690c1e23c4492801280331fac05a87eb003e171c02f84fb025a01ec40d400d800a27140004005800a105c00187c7102600340088023062200ec2db85a112cd003640e8011000a204c188800d03f61f7c1ad802d0002169419c886d0ade04dc015400d80460c4416b8049008a0cc403c859f0ae217f42c0815108da21f4043831e800b000c0128011004e00a41888923004600640108001067a08244c085f9038607bc0b889dd023203cc00682d5000a04343ef4021800201fc1048021102d006600c80008053211c02d883d00320cf402a89810bf2070c0f7817105720b544998307070e0e641c9807702c1009e01280110f721ef402d87b7067a01541978019014a08fc2da85570f7626040e1815105aa25240134019867a0062012c01106220ca43d54013808a15842b9897b13ca1602008c80500221e0c00880530022004c012803d12ae1e1a012c01100261e1c189895706d20d2400682f503de25640ee8285005d004600080110026202c01e8957102500460018010803b0cf44c085f902420092008c80b0026004402b805b1082016c24286df1085004600e8001002600441b4895706260d24006804305ea00c421580290ff2020c15385670ae224c41ec4029803e1efa008c3130f7223b447881ef087a1f3c23280291192159c2b883d903fe24bc0ed8011001a0b5427082ef00c60c12018c43d08820da44b58958805f0da44838957029200342ee88fd04f100a63fc81e90f71004e402877d1016005c0098001003b260419e85f9024223e2009c001002600f40f68313003a16b42428969103d004e000801303de0c4c24287bf11e21194220843d09e212741b782f5003b0c4c2e54013800200bc00e8469005207bc09f80130fa100be00083130c2a07bc197846907aa04ec2ff85670ae217dc0ff892f03b6004400682d502e60bbc178830500c613842324029862609fa010c421065a159c2b485570b6e02340104027865a1084203401980de07c2004c1ef03b5001e0fe88cf006a17c40b6806b001208940a5800700d10056018894303ea005423284f7088e00644d182b712ca086c08d804f059900864c885550bcd006e028834f069a0c7400d401f890a005e001881c8027258406c400f89121214417400b8be2002611281868007016c0018810800f034400581948007000c19d81f2800b015400b83fa80071fe4007800300b61e1402d800f0012001400380030082004a00bc38d060d003e0048005002e001c0018909128e0f14007401792120cec01981fb08ca24d447784510bbd001600287f88027073c454879f0636209c0d981e3038900160028000801f07d405883ca800b000c3be80210012000c0028007001e07d4058814b0115003e0048021000e000c014400784920022002c0070012004c0108005025a000c434845d0165001e0108009002610dc0038005002e12e426084bf08ca03940f08027001d005e004805500060084484833b0026073c21b8007000a04b41e685eb085e21844be82bf090211f41c6839b07260e1c02e8399059e253c125827d0a7611940f08027002e02244034013802a0022007c835027a1f92003c33b01460052002c33b001224241e883cd022600841da8003000e118c2328437097213ac44a81cf0bd610bc15f848108fa07fc06f853b003e004c00780050396078c3e4401f80aa218410b897d071a0e6c1c3801f04b2092c13e400783ea0022002c00503d6126c3e580071059009e00281eb10090086004806d067607ec4848465005e118c25c84ff0172008403080a68043119423184b90239004e05185eb085e12040ff87cd0662011404985730b9e20dc03a8834801f008418882eb0b4a21b4275801300ea0d541ad801f0fcd00263fc800300b6003c3c28003001e1dac0048947001e000c01c803f004d00e60018009001e00e2013c02703d202042b3876f132e1dca007c00f009602ea007c33b0096002400783110f6a1ebc1a4400f809a0cb40048947009600840018059001e011c0e780ad013e1b9c1898064808f0134023800880cb1e342bb879c801f00240258059001e0f141e180710f690166026804b00120164023c3f9008d016604f87b303c6031c002404d80960134004404b80020024032803f0096251c02c8309062224240428091025e0cdc2b98569128220941ba87e281230f0c1e280710fd902161e183c500e21f3202cc091128e24240f483c3078a0cb401088c900b222c42b3891d084615c43ea83370fdd012e004806500960cec0128033078a0f0c042403f8012) (q (ReplayFast.packedGroup 2 0x2074243800500ce1f1c00b8005001200d40478003000e01f40008051062e002c0028009011e0004028800700fa0c5c4a5810b12ba004400688170fbe10fc409400d80120a0400f881e801702bc0058072800f004c1ea8009011e0034002800f015e000c0034013811e003400780af002600240fe8005011e) (ReplayFast.packedGroup 0 0x6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14081 : (runProg 6 (evenMask 217) (s14081,get4 s14081 0) p14081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h16 h38 h52 h56 h80 h85 h94 h102 h104 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6333 u16 16) u52 52) u80 80) u116 116)
  have u89 := (R (R (R (R Z6334 u16 16) u52 52) u80 80) u116 116)
  have u59 := (R (R (R (R Z6335 u16 16) u52 52) u80 80) u116 116)
  have u123 := (R (R (R (R Z6336 u16 16) u52 52) u80 80) u116 116)
  have u30 := (R (R (R (R (R Z7440 u16 16) u52 52) u80 80) u94 94) u116 116)
  have u40 := (R (R (R (R (R Z7464 u16 16) u52 52) u80 80) u104 104) u116 116)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s14081 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z7428 u16 16) u80 80),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1158,Z2392,Z3858⟩,⟨(R (R Z270 u8 8) u38 38),(R (R Z1473 u21 21) u25 25),(R (R Z2855 u117 117) u120 120),Z4424⟩,⟨(R Z589 u44 44),Z1813,Z3211,Z5074⟩,⟨Z905,(R u108 Z2198 108),Z3441,(R (R Z6792 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z7488 u16 16) u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u56 Z1210 56),(R u40 Z2437 40),Z3885⟩,⟨Z380,(R u27 Z1554 27),(R u57 Z2947 57),Z4548⟩,⟨Z660,(R u101 Z1894 101),(R u56 Z3269 56),Z5114⟩,⟨(R u27 Z945 27),(R u108 Z2261 108),Z3633,(R (R Z6932 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7792 u52 52) u116 116),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1347,(R u118 Z2584 118),(R Z4044 u8 8)⟩,⟨(R Z455 u89 89),(R u91 Z1598 91),(R u121 Z2981 121),Z4672⟩,⟨Z702,(R u101 Z1999 101),Z3300,Z5163⟩,⟨Z1018,(R u101 Z2304 101),Z3716,(R (R Z7068 u16 16) u80 80)⟩⟩,⟨⟨(R Z164 u8 8),(R u27 Z1399 27),(R (R u118 (R Z2801 u117 117) 118) u120 120),Z4168⟩,⟨Z508,(R u101 (R u65 Z1704 65) 101),(R u121 Z3138 121),(R Z4765 u8 8)⟩,⟨Z768,(R u108 Z2144 108),Z3352,Z5383⟩,⟨Z1095,Z2348,Z3762,Z7205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7448 u16 16) u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1177 85),Z2406,Z3862⟩,⟨(R (R Z296 u69 69) u102 102),(R u30 Z1501 30),(R u56 (R u40 Z2879 40) 56),Z4448⟩,⟨Z605,Z1818,Z3239,Z5081⟩,⟨Z911,(R Z2222 u123 123),Z3508,(R (R Z6874 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z7674 u52 52) u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1232,(R u108 Z2467 108),(R Z3992 u8 8)⟩,⟨(R Z400 u80 80),(R u27 Z1570 27),(R u57 Z2951 57),Z4564⟩,⟨(R Z669 u69 69),Z1958,(R u56 Z3275 56),Z5135⟩,⟨(R u91 Z977 91),(R u108 Z2266 108),Z3641,(R (R Z6941 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7839 u52 52) u116 116),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1356 u89 89) u94 94),Z2594,Z4080⟩,⟨Z472,Z1650,(R (R Z3074 u52 52) u59 59),Z4724⟩,⟨(R (R Z718 u80 80) u94 94),(R u57 Z2067 57),Z3309,Z5172⟩,⟨Z1032,(R u101 Z2313 101),Z3722,Z7112⟩⟩,⟨⟨Z185,(R u27 Z1404 27),Z2806,Z4216⟩,⟨(R u27 Z518 27),(R Z1734 u38 38),(R Z3155 u117 117),(R Z4792 u8 8)⟩,⟨(R Z775 u80 80),(R u108 Z2154 108),Z3373,(R (R Z6716 u16 16) u80 80)⟩,⟨(R u30 Z1112 30),(R Z2355 u38 38),Z3784,(R (R Z7301 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z7457 u16 16) u52 52) u80 80) u116 116),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1187 85),Z2424,Z3868⟩,⟨(R Z322 u8 8),(R u30 Z1505 30),(R u57 Z2926 57),Z4508⟩,⟨(R Z612 u80 80),(R u40 Z1831 40),Z3247,Z5092⟩,⟨Z924,(R u108 Z2253 108),Z3564,(R (R Z6902 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7684 u52 52) u116 116),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1241,(R u121 Z2523 121),(R Z4008 u8 8)⟩,⟨(R (R Z404 u80 80) u104 104),(R u91 Z1584 91),(R u121 Z2973 121),Z4584⟩,⟨(R u30 Z677 30),(R u40 (R u37 Z1962 37) 40),(R u56 Z3281 56),Z5149⟩,⟨Z995,(R u108 Z2270 108),Z3661,Z6976⟩⟩,⟨⟨(R u65 Z118 65),(R u91 Z1380 91),Z2632,Z4128⟩,⟨Z491,(R (R Z1656 u80 80) u94 94),(R u108 Z3094 108),(R Z4752 u8 8)⟩,⟨Z724,(R u121 Z2102 121),(R Z3315 u120 120),Z5180⟩,⟨(R Z1039 u116 116),(R u101 Z2322 101),Z3746,(R (R Z7163 u52 52) u116 116)⟩⟩,⟨⟨Z189,(R u91 Z1424 91),(R u56 Z2813 56),Z4276⟩,⟨(R u91 Z548 91),(R Z1761 u102 102),(R u118 Z3186 118),Z5063⟩,⟨(R u85 (R u65 Z868 65) 85),(R u108 Z2158 108),Z3382,(R (R Z6760 u52 52) u116 116)⟩,⟨(R u85 Z1127 85),(R Z2377 u102 102),Z3823,(R (R Z7399 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z7481 u16 16) u80 80),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1194,Z2431,Z3881⟩,⟨(R Z347 u69 69),(R u30 Z1513 30),(R u121 Z2939 121),Z4528⟩,⟨Z647,(R u108 Z1859 108),Z3264,Z5108⟩,⟨Z933,(R u108 Z2257 108),Z3589,(R (R Z6913 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7764 u52 52) u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1251 u120 120),(R (R Z2563 u52 52) u54 54),(R Z4024 u8 8)⟩,⟨(R u65 Z434 65),(R u91 Z1591 91),(R u121 Z2977 121),Z4620⟩,⟨(R u30 Z688 30),(R u101 Z1995 101),Z3293,Z5156⟩,⟨(R Z1012 u52 52),(R u37 Z2281 37),Z3691,(R (R Z7023 u52 52) u116 116)⟩⟩,⟨⟨(R u65 Z130 65),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z2644 u116 116) u123 123),Z4148⟩,⟨Z501,(R u37 (R u1 Z1672 1) 37),(R u57 Z3112 57),(R Z4758 u8 8)⟩,⟨Z744,Z2134,Z3322,Z5191⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z2332,Z3752,(R (R Z7190 u16 16) u80 80)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R u91 Z1428 91),Z2850,Z4332⟩,⟨(R u91 Z558 91),Z1773,Z3196,Z5067⟩,⟨Z894,Z2170,Z3403,(R (R Z6787 u16 16) u80 80)⟩,⟨(R u118 Z1134 118),Z2382,Z3835,(R (R (R (R Z7407 u16 16) u52 52) u80 80) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7429 u16 16) u80 80),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1173,Z2401,Z3859⟩,⟨(R Z272 u38 38),(R u85 Z1487 85),(R (R Z2856 u117 117) u120 120),Z4428⟩,⟨Z593,Z1814,(R Z3233 u59 59),Z5076⟩,⟨Z906,(R u108 Z2201 108),Z3443,(R (R Z6844 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7508 u52 52) u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u56 Z1219 56),(R u40 Z2443 40),(R Z3980 u8 8)⟩,⟨Z382,(R u27 Z1560 27),(R u57 Z2948 57),Z4552⟩,⟨(R Z665 u69 69),(R u101 Z1895 101),Z3270,Z5129⟩,⟨(R u27 Z954 27),(R u108 Z2262 108),Z3635,(R (R Z6934 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7793 u52 52) u116 116),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1353,(R u118 Z2585 118),(R Z4048 u8 8)⟩,⟨Z459,Z1606,(R u121 Z2982 121),Z4688⟩,⟨Z704,(R u101 Z2000 101),Z3302,Z5164⟩,⟨Z1021,(R u101 Z2307 101),Z3718,(R (R Z7070 u16 16) u80 80)⟩⟩,⟨⟨Z172,(R u27 Z1401 27),(R (R u118 (R (R Z2802 u102 102) u117 117) 118) u120 120),Z4180⟩,⟨Z509,Z1712,(R u121 Z3143 121),(R Z4767 u8 8)⟩,⟨(R Z772 u80 80),(R u108 Z2145 108),Z3353,Z5388⟩,⟨(R u30 Z1106 30),(R Z2351 u38 38),Z3763,(R (R Z7234 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z7449 u16 16) u52 52) u80 80) u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1178 85),Z2407,Z3863⟩,⟨(R (R Z297 u69 69) u102 102),(R u30 Z1502 30),(R u56 (R (R Z2881 u52 52) u54 54) 56),Z4460⟩,⟨(R u108 Z606 108),(R u40 Z1819 40),Z3240,Z5085⟩,⟨Z914,(R u108 Z2250 108),Z3510,(R (R Z6879 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7676,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1233,(R u108 Z2473 108),(R Z3996 u8 8)⟩,⟨(R (R Z401 u80 80) u104 104),(R u27 Z1571 27),(R u57 Z2952 57),Z4568⟩,⟨(R Z670 u69 69),(R u40 (R u37 Z1959 37) 40),Z3276,Z5136⟩,⟨(R u91 Z980 91),(R u108 Z2267 108),Z3642,(R (R (R (R Z6942 u16 16) u52 52) u80 80) u116 116)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7844 u52 52) u116 116),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1358 u89 89) u94 94),Z2606,Z4084⟩,⟨Z475,(R (R Z1653 u80 80) u94 94),(R (R (R Z3076 u44 44) u52 52) u59 59),Z4728⟩,⟨(R (R Z720 u80 80) u94 94),(R u57 Z2076 57),(R Z3311 u120 120),Z5175⟩,⟨Z1036,(R u101 Z2316 101),Z3724,(R (R Z7114 u52 52) u116 116)⟩⟩,⟨⟨Z186,(R u91 Z1421 91),(R u56 Z2807 56),Z4256⟩,⟨(R u27 Z522 27),(R Z1735 u38 38),Z3158,Z5057⟩,⟨Z830,(R u108 Z2155 108),Z3375,(R (R Z6727 u52 52) u116 116)⟩,⟨(R u85 Z1122 85),Z2367,Z3786,(R (R (R (R Z7303 u16 16) u52 52) u80 80) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z7475 u16 16) u52 52) u80 80) u116 116),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1189 85),Z2427,Z3874⟩,⟨(R Z323 u8 8),(R u30 Z1509 30),(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4516⟩,⟨Z618,(R u108 Z1846 108),(R Z3259 u123 123),Z5103⟩,⟨Z927,(R u108 Z2254 108),Z3572,Z6905⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7737 u52 52) u116 116),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1244,(R u121 Z2529 121),(R Z4012 u8 8)⟩,⟨(R (R Z405 u80 80) u104 104),(R u91 Z1585 91),(R u121 Z2974 121),Z4588⟩,⟨(R u30 Z679 30),(R u37 Z1970 37),(R u56 Z3282 56),Z5150⟩,⟨Z1001,(R u108 Z2275 108),Z3670,(R (R Z6978 u52 52) u116 116)⟩⟩,⟨⟨(R u65 Z125 65),(R u91 Z1381 91),Z2639,Z4136⟩,⟨Z497,(R Z1657 u80 80),(R u108 Z3097 108),(R Z4753 u8 8)⟩,⟨Z737,Z2112,(R Z3316 u120 120),Z5181⟩,⟨(R Z1041 u116 116),Z2325,Z3747,(R (R Z7168 u52 52) u116 116)⟩⟩,⟨⟨Z190,(R u91 Z1425 91),(R u56 Z2815 56),Z4292⟩,⟨(R u91 Z550 91),Z1762,Z3187,Z5064⟩,⟨(R u85 (R u65 Z875 65) 85),(R u108 Z2159 108),Z3384,(R (R Z6775 u52 52) u116 116)⟩,⟨(R u118 (R u85 Z1128 85) 118),(R Z2379 u102 102),Z3828,(R (R Z7401 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z7482 u16 16) u80 80),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1199,Z2432,Z3882⟩,⟨(R Z349 u69 69),(R u30 Z1518 30),(R u121 Z2942 121),Z4532⟩,⟨Z650,(R (R Z1867 u104 104) u116 116),Z3265,Z5109⟩,⟨Z934,(R u108 Z2258 108),Z3613,(R (R Z6917 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7765 u52 52) u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u30 Z1324 30),(R Z2565 u52 52),(R Z4028 u8 8)⟩,⟨(R u65 Z437 65),(R u91 Z1592 91),(R u121 Z2978 121),Z4644⟩,⟨Z689,(R u101 Z1996 101),Z3294,Z5158⟩,⟨(R Z1013 u52 52),(R u37 Z2284 37),Z3692,(R (R Z7027 u52 52) u116 116)⟩⟩,⟨⟨Z141,(R u27 Z1396 27),(R Z2646 u123 123),Z4152⟩,⟨Z504,(R u101 (R u65 Z1692 65) 101),(R u57 Z3118 57),(R Z4759 u8 8)⟩,⟨Z761,Z2135,Z3337,Z5192⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z2341,Z3754,(R (R Z7192 u16 16) u80 80)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R u91 Z1429 91),Z2852,Z4348⟩,⟨Z560,Z1787,(R u118 Z3198 118),Z5070⟩,⟨Z896,(R (R Z2193 u44 44) u59 59),Z3432,(R (R Z6788 u16 16) u80 80)⟩,⟨(R u118 Z1137 118),Z2383,Z3840,(R (R Z7409 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R Z7430 u16 16) u52 52) u80 80) u116 116),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1175 85),Z2403,Z3860⟩,⟨Z287,(R u85 Z1493 85),(R u56 (R u40 Z2867 40) 56),Z4432⟩,⟨(R u108 Z595 108),Z1815,(R Z3234 u59 59),Z5078⟩,⟨Z908,(R u108 Z2203 108),Z3491,(R (R Z6852 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7648 u52 52) u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1228,(R u40 Z2449 40),(R Z3984 u8 8)⟩,⟨Z385,(R u27 Z1564 27),(R u57 Z2949 57),Z4556⟩,⟨(R Z666 u69 69),(R u101 Z1898 101),(R u56 Z3272 56),Z5131⟩,⟨(R u91 Z967 91),(R u108 Z2263 108),Z3637,(R (R Z6936 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7833 u52 52) u116 116),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1354 u89 89) u94 94),(R u118 Z2586 118),Z4052⟩,⟨Z463,(R u30 Z1621 30),Z3052,Z4692⟩,⟨Z706,(R u56 (R u40 Z2028 40) 56),Z3303,Z5165⟩,⟨Z1027,(R u101 Z2310 101),Z3719,(R (R Z7072 u16 16) u80 80)⟩⟩,⟨⟨Z183,(R u27 Z1402 27),(R (R u118 (R (R Z2803 u102 102) u117 117) 118) u120 120),Z4184⟩,⟨Z510,Z1726,(R u121 Z3144 121),(R Z4777 u8 8)⟩,⟨(R Z773 u80 80),(R u108 Z2147 108),Z3359,Z5401⟩,⟨Z1107,(R Z2353 u38 38),Z3776,(R (R Z7253 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7451 u16 16) u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1184,Z2414,Z3864⟩,⟨(R (R Z298 u69 69) u102 102),(R u30 Z1503 30),(R u57 Z2915 57),Z4464⟩,⟨(R u108 Z607 108),Z1822,Z3245,Z5086⟩,⟨Z920,(R u108 Z2251 108),Z3512,Z6891⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z7678 u52 52) u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1235,(R u57 Z2490 57),(R Z4000 u8 8)⟩,⟨(R Z402 u104 104),(R u27 Z1572 27),(R u57 Z2954 57),Z4572⟩,⟨Z671,(R u40 (R u37 Z1960 37) 40),(R u56 Z3278 56),Z5137⟩,⟨Z989,(R u108 Z2268 108),Z3644,(R (R Z6945 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7845 u52 52) u116 116),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z2616 u52 52) u59 59),Z4088⟩,⟨Z478,(R Z1654 u94 94),(R (R (R Z3077 u44 44) u52 52) u59 59),Z4732⟩,⟨(R (R Z721 u80 80) u94 94),(R u121 Z2093 121),(R Z3312 u120 120),Z5176⟩,⟨(R Z1037 u116 116),(R u101 Z2317 101),Z3742,(R (R Z7133 u52 52) u116 116)⟩⟩,⟨⟨Z187,(R u91 Z1422 91),(R u56 Z2810 56),Z4264⟩,⟨(R u27 Z531 27),(R Z1759 u102 102),(R u30 Z3174 30),Z5059⟩,⟨(R u85 (R u65 Z862 65) 85),(R u108 Z2156 108),Z3376,(R (R Z6733 u16 16) u80 80)⟩,⟨(R u85 Z1124 85),Z2374,Z3787,(R (R Z7358 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7477 u16 16) u80 80),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1190 85),Z2429,Z3875⟩,⟨(R Z324 u8 8),(R u30 Z1511 30),(R u121 Z2931 121),Z4520⟩,⟨Z640,Z1848,(R Z3260 u123 123),Z5106⟩,⟨Z930,(R u108 Z2255 108),Z3574,Z6907⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7755 u52 52) u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1249 u120 120),(R Z2537 u117 117),(R Z4016 u8 8)⟩,⟨(R u1 Z411 1),(R u91 Z1586 91),(R u121 Z2975 121),Z4612⟩,⟨Z680,(R u37 Z1971 37),(R u56 Z3284 56),Z5154⟩,⟨Z1003,Z2276,Z3689,(R (R Z6997 u52 52) u116 116)⟩⟩,⟨⟨(R u65 Z127 65),(R u91 Z1387 91),(R (R Z2641 u116 116) u123 123),Z4140⟩,⟨Z498,(R (R Z1658 u80 80) u94 94),(R (R Z3100 u116 116) u123 123),(R Z4754 u8 8)⟩,⟨Z739,Z2117,Z3317,Z5182⟩,⟨(R u85 Z1070 85),Z2329,Z3749,(R (R Z7169 u52 52) u116 116)⟩⟩,⟨⟨Z191,(R u91 Z1426 91),Z2819,Z4308⟩,⟨(R u91 Z554 91),(R Z1763 u102 102),(R u118 Z3192 118),Z5065⟩,⟨Z883,Z2161,Z3385,(R (R Z6781 u16 16) u80 80)⟩,⟨(R u118 (R u85 Z1131 85) 118),(R Z2380 u102 102),Z3829,(R (R Z7405 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z7484 u16 16) u52 52) u80 80) u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1201,Z2433,Z3883⟩,⟨(R Z350 u69 69),(R u30 Z1519 30),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4536⟩,⟨Z654,(R u37 Z1879 37),(R u56 Z3266 56),Z5112⟩,⟨Z936,(R u108 Z2259 108),Z3620,Z6922⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7783 u52 52) u116 116),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1327,(R u118 Z2573 118),(R Z4032 u8 8)⟩,⟨(R u65 Z441 65),(R u91 Z1596 91),(R u121 Z2979 121),Z4664⟩,⟨(R u30 Z690 30),(R u101 Z1997 101),Z3296,Z5159⟩,⟨(R Z1014 u52 52),(R u37 Z2285 37),Z3696,(R (R Z7032 u52 52) u116 116)⟩⟩,⟨⟨Z161,(R u27 Z1397 27),(R u118 Z2797 118),Z4156⟩,⟨Z506,(R u101 (R u65 Z1698 65) 101),(R u121 Z3132 121),(R Z4761 u8 8)⟩,⟨Z764,(R Z2138 u44 44),Z3341,Z5211⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z2342,Z3756,(R (R Z7196 u16 16) u80 80)⟩⟩,⟨⟨Z247,Z1446,(R (R Z2853 u117 117) u120 120),Z4384⟩,⟨Z565,Z1788,(R u118 Z3201 118),Z5071⟩,⟨Z898,(R (R Z2194 u44 44) u59 59),Z3437,(R (R (R (R Z6789 u16 16) u52 52) u80 80) u116 116)⟩,⟨(R u118 Z1140 118),Z2388,Z3845,(R (R Z7410 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7447 u16 16) u80 80),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u85 Z1176 85),Z2404,Z3861⟩,⟨(R (R Z295 u69 69) u102 102),(R (R Z1496 u89 89) u94 94),(R u56 (R u40 Z2869 40) 56),Z4436⟩,⟨(R u108 Z600 108),Z1817,(R Z3236 u59 59),Z5079⟩,⟨Z909,(R u108 Z2205 108),Z3495,(R (R Z6870 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7656 u52 52) u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1229,(R (R Z2458 u16 16) u44 44),(R Z3988 u8 8)⟩,⟨Z391,(R u27 Z1566 27),(R u57 Z2950 57),Z4560⟩,⟨(R Z668 u69 69),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),(R u56 Z3273 56),Z5132⟩,⟨(R u91 Z971 91),(R u108 Z2264 108),Z3639,(R (R Z6940 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7838 u52 52) u116 116),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1355 u89 89) u94 94),(R Z2591 u116 116),Z4072⟩,⟨Z471,Z1641,(R (R (R Z3073 u44 44) u52 52) u59 59),Z4704⟩,⟨Z715,(R u40 (R (R Z2033 u8 8) u38 38) 40),Z3306,Z5171⟩,⟨Z1029,(R u101 Z2311 101),Z3721,(R (R (R (R Z7078 u16 16) u52 52) u80 80) u116 116)⟩⟩,⟨⟨Z184,(R u27 Z1403 27),(R u118 (R (R Z2804 u102 102) u117 117) 118),Z4188⟩,⟨Z511,(R Z1733 u38 38),(R u121 Z3150 121),(R Z4789 u8 8)⟩,⟨(R Z774 u80 80),Z2150,Z3372,Z5433⟩,⟨(R u30 Z1109 30),(R Z2354 u38 38),Z3780,(R (R Z7283 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7452 u16 16) u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1186 85),Z2418,Z3866⟩,⟨Z300,(R u30 Z1504 30),(R u57 Z2923 57),Z4476⟩,⟨(R u108 Z611 108),(R u40 Z1825 40),Z3246,Z5087⟩,⟨Z922,(R u108 Z2252 108),Z3540,Z6901⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z7683 u52 52) u116 116),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1238,(R u121 Z2516 121),(R Z4004 u8 8)⟩,⟨(R (R Z403 u80 80) u104 104),(R u91 Z1580 91),Z2972,Z4580⟩,⟨Z676,(R u40 (R u37 Z1961 37) 40),(R u56 Z3279 56),Z5148⟩,⟨Z992,(R u108 Z2269 108),Z3645,Z6949⟩⟩,⟨⟨(R u65 Z117 65),(R u91 Z1379 91),(R (R Z2619 u52 52) u59 59),Z4116⟩,⟨Z488,(R (R Z1655 u80 80) u94 94),(R u108 Z3090 108),(R Z4751 u8 8)⟩,⟨(R (R Z723 u80 80) u94 94),(R u121 Z2100 121),(R Z3314 u120 120),Z5177⟩,⟨(R Z1038 u116 116),(R u101 Z2320 101),Z3743,(R (R Z7159 u52 52) u116 116)⟩⟩,⟨⟨Z188,(R u91 Z1423 91),(R u56 Z2811 56),Z4272⟩,⟨(R u91 Z544 91),(R Z1760 u102 102),(R Z3179 u54 54),Z5061⟩,⟨(R u65 Z866 65),(R u108 Z2157 108),Z3380,(R (R Z6744 u52 52) u116 116)⟩,⟨(R u118 (R u85 Z1125 85) 118),(R Z2376 u102 102),Z3789,(R (R Z7394 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z7479 u16 16) u52 52) u80 80) u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1193,Z2430,Z3880⟩,⟨Z334,(R u30 Z1512 30),(R u121 Z2933 121),Z4524⟩,⟨Z643,(R u108 Z1853 108),(R Z3263 u123 123),Z5107⟩,⟨Z932,(R u108 Z2256 108),Z3579,Z6911⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7759 u52 52) u116 116),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1250 u120 120),Z2541,(R Z4020 u8 8)⟩,⟨(R Z429 u25 25),(R u91 Z1590 91),(R u121 Z2976 121),Z4616⟩,⟨(R u30 Z681 30),(R u37 Z1973 37),Z3291,Z5155⟩,⟨(R Z1011 u52 52),(R u37 Z2278 37),Z3690,(R (R Z7005 u52 52) u116 116)⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1388 91),(R (R Z2642 u116 116) u123 123),Z4144⟩,⟨Z499,(R u37 (R u1 Z1666 1) 37),(R u57 Z3106 57),(R Z4756 u8 8)⟩,⟨Z742,Z2122,Z3319,Z5190⟩,⟨(R u85 (R Z1089 u69 69) 85),Z2330,Z3750,(R (R Z7173 u16 16) u80 80)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R u91 Z1427 91),Z2824,Z4320⟩,⟨(R u91 Z555 91),Z1765,(R u118 Z3195 118),Z5066⟩,⟨Z887,Z2168,Z3390,(R (R Z6783 u16 16) u80 80)⟩,⟨Z1133,(R Z2381 u102 102),Z3830,(R (R Z7406 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z7485 u16 16) u52 52) u80 80) u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u56 Z1208 56),Z2435,Z3884⟩,⟨(R Z352 u69 69),Z1553,Z2946,Z4544⟩,⟨Z656,(R (R u37 Z1888 37) u38 38),Z3267,Z5113⟩,⟨(R u27 Z941 27),(R u108 Z2260 108),Z3632,Z6926⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7787 u52 52) u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1331 u25 25),(R u118 Z2574 118),(R Z4040 u8 8)⟩,⟨(R u65 Z450 65),(R u91 Z1597 91),(R u121 Z2980 121),Z4668⟩,⟨(R u30 Z691 30),(R u101 Z1998 101),Z3297,Z5162⟩,⟨(R Z1015 u52 52),(R u37 Z2291 37),Z3708,(R (R Z7033 u52 52) u116 116)⟩⟩,⟨⟨(R Z163 u8 8),(R u27 Z1398 27),(R (R u118 (R (R Z2800 u102 102) u117 117) 118) u120 120),Z4160⟩,⟨Z507,(R u101 (R u65 Z1703 65) 101),(R u121 Z3137 121),(R Z4762 u8 8)⟩,⟨Z765,(R Z2143 u44 44),Z3351,Z5317⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z2345,Z3760,(R (R (R (R Z7198 u16 16) u52 52) u80 80) u116 116)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z1447,(R (R Z2854 u117 117) u120 120),Z4416⟩,⟨(R (R Z588 u16 16) u44 44),Z1812,(R Z3207 u94 94),Z5072⟩,⟨Z901,(R u108 Z2197 108),Z3439,(R (R Z6791 u16 16) u80 80)⟩,⟨Z1148,Z2389,Z3854,(R (R Z7424 u16 16) u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14081 ok14081)
