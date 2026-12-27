import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s30286 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3326221) (lf 1153049057888829460) (lf 155655)) (node (lf 92919941079177) (lf 1135012668542779456) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115557171377) (lf 9298113868637915480104) (lf 106115557171377) (lf 106115557171377)) (node (lf 16846282987) (lf 999895880608145456) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403111059) (lf 3195205) (lf 10737762336) (lf 10403111059)) (node (lf 131403384938639) (lf 94568603549726) (lf 131403384938639) (lf 131403384938639)) (node (lf 8043744303020015894674) (lf 9298239979323086733370) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192074417) (lf 81372987605012) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 51129505521691) (lf 3309953) (lf 990888681219162154) (lf 51129505521691)) (node (lf 1564857) (lf 123159664394326) (lf 1564857) (lf 1564857)) (node (lf 68725718605853) (lf 2023560) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023639) (lf 1062971566977810526) (lf 2023639) (lf 2023639))) (node (node (lf 10625756967207516225564) (lf 783713205909569566) (lf 140752253354076) (lf 10625756967207516225564)) (node (lf 33538661785629) (lf 864786790262095900) (lf 33538661785629) (lf 33538661785629)) (node (lf 15504023779) (lf 990876586591281178) (lf 15504023779) (lf 15504023779)) (node (lf 140203773386943) (lf 8781650056275731136526) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1335443) (lf 3522845) (lf 8781388854094412939290) (lf 1335443)) (node (lf 8560118009301034123428) (lf 1026938375871692886) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1859779) (lf 7822284272944942678060) (lf 1859779) (lf 1859779)) (node (lf 139104396091621) (lf 14765416540) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 954862087250813074) (lf 3293533) (lf 8707709967489032486944) (lf 954862087250813074)) (node (lf 62125695672361) (lf 105564391079976) (lf 62125695672361) (lf 62125695672361)) (node (lf 1098999269653364884) (lf 8412724220483030745172) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1007715) (lf 1071941382837223450) (lf 1007715) (lf 1007715))) (node (node (lf 85837127663781805736280084) (lf 13087801408) (lf 1062970465587003434) (lf 85837127663781805736280084)) (node (lf 3825639449) (lf 139654620758136) (lf 3825639449) (lf 3825639449)) (node (lf 1135028616763703500) (lf 738668407637180430) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 16980599019) (lf 6051225688587089690638) (lf 16980599019) (lf 16980599019))) (node (node (lf 15235063971) (lf 878307491728326696) (lf 1153049062720667740) (lf 15235063971)) (node (lf 139101174472877) (lf 963886874261880860) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307497681061) (lf 1112485875721568288) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023611969) (lf 6051252713483388846100) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 92919001325703) (lf 3326251) (lf 1044938477978222618) (lf 92919001325703)) (node (lf 3288703013) (lf 1135033563021803622) (lf 3288703013) (lf 3288703013)) (node (lf 1794243) (lf 9371909854331165917228) (lf 1794243) (lf 1794243)) (node (lf 69826438291503) (lf 17180917879) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7895918115861830975622) (lf 3342701) (lf 1153049058694135840) (lf 7895918115861830975622)) (node (lf 864788446912544936) (lf 105564793733166) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8120885273) (lf 9150666042126304673878) (lf 8120885273) (lf 8120885273)) (node (lf 2056371) (lf 103363220308010) (lf 2056371) (lf 2056371))) (node (node (lf 122606352326811) (lf 17046790270) (lf 15570698288) (lf 122606352326811)) (node (lf 16711622809) (lf 8855392002071987912728) (lf 16711622809) (lf 16711622809)) (node (lf 140202699612319) (lf 1152999578522771470) (lf 140202699612319) (lf 140202699612319)) (node (lf 114852675792889672658288700) (lf 8781388847497343172622) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 125906229469349) (lf 864786795295408174) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341871) (lf 1144050653250650140) (lf 8523341871) (lf 8523341871)) (node (lf 1108016365787996386) (lf 98417296883748) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 141304358969585) (lf 990873288056324116) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1216014782356905990) (lf 3359035) (lf 9445732849527552720922) (lf 1216014782356905990)) (node (lf 1062952877965025444) (lf 116558433779736) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16040845519) (lf 9150539919346505515054) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762365821102) (lf 140753059078272) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 828750302635262088) (lf 3473785) (lf 120957285662756) (lf 828750302635262088)) (node (lf 93091568025198314593337364) (lf 139650460008506) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241869851) (lf 135805658841139) (lf 6241869851) (lf 6241869851)) (node (lf 16712114405) (lf 990895281242079292) (lf 16712114405) (lf 16712114405))) (node (node (lf 8191210140627843072142) (lf 1116999920173121560) (lf 122058407919676) (lf 8191210140627843072142)) (node (lf 35738222026805) (lf 954855485616750620) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510321697) (lf 990873288056397844) (lf 6510321697) (lf 6510321697)) (node (lf 139104664395965) (lf 8781442890692871716878) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 11342766215) (lf 1008908580441292858) (lf 11342766215) (lf 11342766215)) (node (lf 70922862567473) (lf 8855401012569777553438) (lf 70922862567473) (lf 70922862567473)) (node (lf 1080992019110461608) (lf 135804584968234) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 9482770506747171700928) (lf 120956211920916) (lf 9482770506747171700928) (lf 9482770506747171700928))))) (node (node (node (node (lf 1106053) (lf 3293455) (lf 720660605593452570) (lf 1106053)) (node (lf 128104447402121) (lf 963886881576763476) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197728433) (lf 8264925065921484406828) (lf 141300197728433) (lf 141300197728433)) (node (lf 59930565189677) (lf 1112518862144634928) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 29139004497941) (lf 3342661) (lf 1153009474127347744) (lf 29139004497941)) (node (lf 1071953480082833550) (lf 105563719991326) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 761941) (lf 9371909865326282195008) (lf 761941) (lf 761941)) (node (lf 141303419347177) (lf 999880490264281108) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 6241361947) (lf 1597468) (lf 1071953475719790634) (lf 6241361947)) (node (lf 1564851) (lf 138553498501216) (lf 1564851) (lf 1564851)) (node (lf 68725718556701) (lf 122054918463582) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303956185273) (lf 130857454076014) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 123705863954585) (lf 864777999202385950) (lf 140752387571806) (lf 123705863954585)) (node (lf 95509714830349899919687724) (lf 837768490630152220) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15504007331) (lf 1112511164086730778) (lf 15504007331) (lf 15504007331)) (node (lf 9445881518900173848766) (lf 1153049057486176270) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 10000343173) (lf 3178785) (lf 990876586591207450) (lf 10000343173)) (node (lf 10994736881380318609451) (lf 1135024766928781398) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 876623) (lf 9150449846254446313516) (lf 876623) (lf 876623)) (node (lf 139104127590605) (lf 14899634270) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1237015) (lf 3318163) (lf 15570567200) (lf 1237015)) (node (lf 11216124826914795126824) (lf 95669054717996) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1108007568553951382) (lf 9150611997831264501844) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 111830139851395718072385586) (lf 990879888079290400) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52229017165851) (lf 14362894422) (lf 1062971565098647594) (lf 52229017165851)) (node (lf 8120705081) (lf 1008889885857382424) (lf 8120705081) (lf 8120705081)) (node (lf 53332690001951) (lf 846754799298174990) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114816731) (lf 8707556835206096961550) (lf 17114816731) (lf 17114816731))) (node (node (lf 29140078370853) (lf 1135014319756378152) (lf 8781713150650979549278) (lf 29140078370853)) (node (lf 1135012671898730676) (lf 1135023662652096540) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 134706081079461) (lf 16577200160) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926889525345) (lf 87970862596116) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 92368171745412) (lf 3309873) (lf 122056126218266) (lf 92368171745412)) (node (lf 7315267629) (lf 1135039060579942512) (lf 7315267629) (lf 7315267629)) (node (lf 1925259) (lf 9298167914032467279916) (lf 1925259) (lf 1925259)) (node (lf 110621361578709332567638062) (lf 127558114238556) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 88520954929301) (lf 3309935) (lf 11006197796) (lf 88520954929301)) (node (lf 1466419) (lf 131953073193006) (lf 1466419) (lf 1466419)) (node (lf 991317) (lf 9298276032309361573990) (lf 991317) (lf 991317)) (node (lf 9224480056518695862450) (lf 15570370602) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122606352326799) (lf 878294296514854936) (lf 8191345257408394657840) (lf 122606352326799)) (node (lf 94905178124558541550665770) (lf 9150548914451132366872) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9371954918371161194654) (lf 693635709898276884) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224768221) (lf 990869989521440782) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6641602578041397330052) (lf 1035935128356700206) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575583) (lf 7084324430306089467934) (lf 12953575583) (lf 12953575583)) (node (lf 132506789404901) (lf 12013830180) (lf 132506789404901) (lf 132506789404901)) (node (lf 141304358904001) (lf 1153002877057581076) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 927828394254614662) (lf 3506491) (lf 9445795899922336022554) (lf 927828394254614662)) (node (lf 26941189316623) (lf 11677319196) (lf 26941189316623) (lf 26941189316623)) (node (lf 131956429406412) (lf 9298276001523035996206) (lf 131956429406412) (lf 131956429406412)) (node (lf 70926084202605) (lf 792711608869978126) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10404224882845128286226) (lf 3375485) (lf 130852890460196) (lf 10404224882845128286226)) (node (lf 103915996881045) (lf 131954281152576) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584825608357357961242) (lf 81372987678740) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980549845) (lf 14765064284) (lf 16980549845) (lf 16980549845))) (node (node (lf 35736342749213) (lf 107213926793244) (lf 140750105870396) (lf 35736342749213)) (node (lf 33539064504365) (lf 810742494416699420) (lf 33539064504365) (lf 33539064504365)) (node (lf 141302345490653) (lf 1153002877058211860) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872513900345000124) (lf 122055320911886) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11745419399) (lf 1135014320964337722) (lf 11745419399) (lf 11745419399)) (node (lf 96716463925156082222497824) (lf 9298239963929923944478) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925227) (lf 135805524607018) (lf 1925227) (lf 1925227)) (node (lf 9482761497348356702400) (lf 130851816718356) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 8117288053041151606810) (lf 1597573)) (node (lf 101716168319113) (lf 1035944475614822484) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197630113) (lf 6862999537914772619308) (lf 141300197630113) (lf 141300197630113)) (node (lf 68726792429613) (lf 12616958003) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10182981046451145187346) (lf 3293515) (lf 8191147090228696973344) (lf 10182981046451145187346)) (node (lf 1450033) (lf 125354929586206) (lf 1450033) (lf 1450033)) (node (lf 7852499029) (lf 9298276011418640646208) (lf 7852499029) (lf 7852499029)) (node (lf 16175177905) (lf 1153002877595156500) (lf 16175177905) (lf 16175177905))) (node (node (lf 51129505521685) (lf 11543863340) (lf 1062952873400696874) (lf 51129505521685)) (node (lf 1564823) (lf 136354743648356) (lf 1564823) (lf 1564823)) (node (lf 12839492372788973043740) (lf 16577790088) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1121531563521933496) (lf 1153052355618406510) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 123156108132504) (lf 1080950781316562974) (lf 130857722298476) (lf 123156108132504)) (node (lf 106115557187765) (lf 954865381221548060) (lf 106115557187765) (lf 106115557187765)) (node (lf 7315693667) (lf 1071955127940530202) (lf 7315693667) (lf 7315693667)) (node (lf 70927023841393) (lf 5903651739295679725588) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1543626759) (lf 3309861) (lf 96767358402586) (lf 1543626759)) (node (lf 26941055131685) (lf 1117015865977405536) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679555) (lf 8412670155297269645356) (lf 1679555) (lf 1679555)) (node (lf 8855504637150434525356) (lf 2023656) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268893331) (lf 3359079) (lf 8191345248612301635616) (lf 10268893331)) (node (lf 106114751783085) (lf 116559775957036) (lf 106114751783085) (lf 106114751783085)) (node (lf 712789) (lf 9150666041026793046100) (lf 712789) (lf 712789)) (node (lf 2007251) (lf 846766899026427940) (lf 2007251) (lf 2007251))) (node (node (lf 52228882915351) (lf 15302418532) (lf 1153052355081388074) (lf 52228882915351)) (node (lf 12416622761) (lf 7822194189957278826520) (lf 12416622761) (lf 12416622761)) (node (lf 105784551419033653416149022) (lf 990890333842407438) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9372081034554964132026) (lf 87970459942926) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10773348923201055662114) (lf 878300894926897196) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1564735) (lf 1117015860944044060) (lf 1564735) (lf 1564735)) (node (lf 1099005867797004452) (lf 127554086658080) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 70926621089857) (lf 9445453623052120358932) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1171595) (lf 3473717) (lf 140747824168986) (lf 1171595)) (node (lf 103915728511141) (lf 1144050654123114616) (lf 103915728511141) (lf 103915728511141)) (node (lf 15906611405) (lf 9371972904725949218860) (lf 15906611405) (lf 15906611405)) (node (lf 140203907735783) (lf 1071977669606621276) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 101715631349909) (lf 3359091) (lf 1062939679261016100) (lf 101715631349909)) (node (lf 417811) (lf 102266661453876) (lf 417811) (lf 417811)) (node (lf 794649) (lf 9372081028500401651824) (lf 794649) (lf 794649)) (node (lf 8121131093) (lf 11812274224) (lf 8121131093) (lf 8121131093))) (node (node (lf 105014032031887) (lf 878300893584719896) (lf 9445723854422925869104) (lf 105014032031887)) (node (lf 138001528627387) (lf 963857187447488540) (lf 138001528627387) (lf 138001528627387)) (node (lf 1843297) (lf 738671710735466516) (lf 1843297) (lf 1843297)) (node (lf 139105067049149) (lf 1071934784022069262) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8412526040113556504708) (lf 954870335466537012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325179) (lf 9371720695450234617886) (lf 17114325179) (lf 17114325179)) (node (lf 132506789404841) (lf 1062947929356861476) (lf 132506789404841) (lf 132506789404841)) (node (lf 141304224751809) (lf 8191147083631627206676) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1204243) (lf 3326269) (lf 90170691190816) (lf 1204243)) (node (lf 25841409253391) (lf 14362001436) (lf 25841409253391) (lf 25841409253391)) (node (lf 16107962574) (lf 9298023803242437673012) (lf 16107962574) (lf 16107962574)) (node (lf 1657395039200723052) (lf 999877191729397774) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 837756402512576650) (lf 3473789) (lf 8707854084876131860516) (lf 837756402512576650)) (node (lf 6936804533563976614036) (lf 117661971955796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832853147) (lf 135800692998180) (lf 14832853147) (lf 14832853147)) (node (lf 16443416757) (lf 15973023854) (lf 16443416757) (lf 16443416757))) (node (node (lf 53330676293663) (lf 123154631229468) (lf 8781641074365243818044) (lf 53330676293663)) (node (lf 68723570860077) (lf 963864884028997660) (lf 68723570860077) (lf 68723570860077)) (node (lf 141302345490593) (lf 84665818234906) (lf 141302345490593) (lf 141302345490593)) (node (lf 2089087) (lf 140747018862606) (lf 2089087) (lf 2089087))) (node (node (lf 1384489) (lf 963877535526600768) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268019740704) (lf 7822203205952626606120) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8255299691) (lf 846773490995847216) (lf 8255299691) (lf 8255299691)) (node (lf 3514795) (lf 8707854076080038838292) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597575) (lf 3244315) (lf 738675004102967322) (lf 1597575)) (node (lf 128105521225897) (lf 1135023663659057236) (lf 128105521225897) (lf 128105521225897)) (node (lf 9445602264933595480224) (lf 7084387488397454164012) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13429788191944845590572) (lf 127555965780019) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 99516071190661) (lf 3178845) (lf 9445525687243228184608) (lf 99516071190661)) (node (lf 35737416622121) (lf 139648580960286) (lf 35737416622121) (lf 35737416622121)) (node (lf 134155184283858) (lf 8855401042256591503444) (lf 134155184283858) (lf 134155184283858)) (node (lf 17248952497) (lf 990876589544407066) (lf 17248952497) (lf 17248952497))) (node (node (lf 4093878293) (lf 13087703092) (lf 15838576682) (lf 4093878293)) (node (lf 2023575) (lf 138553901154406) (lf 2023575) (lf 2023575)) (node (lf 9298167940976811344076) (lf 666610813599121422) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8389615723) (lf 1044916486940033038) (lf 8389615723) (lf 8389615723))) (node (node (lf 1335331) (lf 1144001176099864606) (lf 8707863122861712195676) (lf 1335331)) (node (lf 139100906021045) (lf 1135009369000722460) (lf 139100906021045) (lf 139100906021045)) (node (lf 7852564517) (lf 1112479278651703328) (lf 7852564517) (lf 7852564517)) (node (lf 70927023808609) (lf 84672327663636) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11208302727) (lf 3162411) (lf 8707655920994969059354) (lf 11208302727)) (node (lf 59926403964965) (lf 1117018065000661092) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695939) (lf 9298113870836938735660) (lf 1695939) (lf 1695939)) (node (lf 1957999) (lf 15973376110) (lf 1957999) (lf 1957999))) (node (node (lf 10671546515) (lf 3178861) (lf 9445723845626832846880) (lf 10671546515)) (node (lf 132504104607919) (lf 136350985551916) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120967255) (lf 9372062998708729348180) (lf 8120967255) (lf 8120967255)) (node (lf 2023635) (lf 1062939681140604964) (lf 2023635) (lf 2023635))) (node (node (lf 86441664369572614550765582) (lf 16644137080) (lf 8707709976285125509168) (lf 86441664369572614550765582)) (node (lf 12953526425) (lf 9371720692151699734552) (lf 12953526425) (lf 12953526425)) (node (lf 123710025195679) (lf 127555362471950) (lf 123710025195679) (lf 123710025195679)) (node (lf 70926889361469) (lf 9445453619753585475598) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 99517413499043) (lf 1008900883859898412) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523358271) (lf 1117024657037197340) (lf 8523358271) (lf 8523358271)) (node (lf 13208400242012121219110) (lf 1071944679626792992) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 141304359002361) (lf 8707601874500905631764) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 17985536028) (lf 3424567) (lf 8781641055673546145818) (lf 17985536028)) (node (lf 103365905588388) (lf 10200776728) (lf 103365905588388) (lf 103365905588388)) (node (lf 7449731087) (lf 9372062976718496792620) (lf 7449731087) (lf 7449731087)) (node (lf 140203773255855) (lf 1153057309192093790) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 720660063086346376) (lf 3375481) (lf 8191147092427720228900) (lf 720660063086346376)) (node (lf 1466515) (lf 125356808634426) (lf 1466515) (lf 1466515)) (node (lf 1794139) (lf 16576307242) (lf 1794139) (lf 1794139)) (node (lf 8389566517) (lf 1062946278210371632) (lf 8389566517) (lf 8389566517))) (node (node (lf 7010483411371519295630) (lf 963853892469833752) (lf 1062977067220303920) (lf 7010483411371519295630)) (node (lf 9224227824150620029082) (lf 1144001175226662940) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8657838175) (lf 846758097833058324) (lf 8657838175) (lf 8657838175)) (node (lf 141304224653501) (lf 8117360104038119899150) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6912548903) (lf 1080971125033140276) (lf 6912548903) (lf 6912548903)) (node (lf 1581121) (lf 8265096195010743402526) (lf 1581121) (lf 1581121)) (node (lf 136904835899561) (lf 417834) (lf 136904835899561) (lf 136904835899561)) (node (lf 141303956250849) (lf 9445525680646158417940) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 5570256915) (lf 3440961) (lf 8707601881097975398432) (lf 5570256915)) (node (lf 131403519221927) (lf 16643981340) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916691) (lf 7896161328929044070458) (lf 14295916691) (lf 14295916691)) (node (lf 16175194349) (lf 1152999579060273166) (lf 16175194349) (lf 16175194349))) (node (node (lf 8043618172539877081226) (lf 3408255) (lf 9445732855025110859812) (lf 8043618172539877081226)) (node (lf 516147) (lf 131955623329876) (lf 516147) (lf 516147)) (node (lf 14698569883) (lf 135802303610940) (lf 14698569883) (lf 14698569883)) (node (lf 974935) (lf 1062970467466182748) (lf 974935) (lf 974935))) (node (node (lf 53330676293657) (lf 136348770959388) (lf 122060555403356) (lf 53330676293657)) (node (lf 68723839311925) (lf 1116987273641295900) (lf 68723839311925) (lf 68723839311925)) (node (lf 17248821409) (lf 846775146571595802) (lf 17248821409) (lf 17248821409)) (node (lf 115457138711704186634747966) (lf 8781641049076476379150) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1333096278779019300) (lf 1080969473014235200) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 141300197744829) (lf 8265096200508301541416) (lf 141300197744829) (lf 141300197744829)) (node (lf 16040960235) (lf 16577331248) (lf 16040960235) (lf 16040960235)) (node (lf 3195149) (lf 8781650059574266019860) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 286727) (lf 3162383) (lf 8781713109969049321492) (lf 286727)) (node (lf 128104447402149) (lf 1135014321366990912) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115557171361) (lf 9371900844932887904296) (lf 106115557171361) (lf 106115557171361)) (node (lf 1126030764565946594) (lf 127555160399920) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 14161240211) (lf 3227973) (lf 990879885126090784) (lf 14161240211)) (node (lf 131404458745999) (lf 95668115193886) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 9298276008120105762874) (lf 1744981) (lf 1744981)) (node (lf 17248952559) (lf 792714907404861460) (lf 17248952559) (lf 17248952559))) (node (node (lf 1946378261) (lf 10201686040) (lf 999895880608120874) (lf 1946378261)) (node (lf 1515687) (lf 139652339056726) (lf 1515687) (lf 1515687)) (node (lf 68725987057749) (lf 120955406614579) (lf 68725987057749) (lf 68725987057749)) (node (lf 2039929) (lf 1071978766232567902) (lf 2039929) (lf 2039929))) (node (node (lf 10625756967207516225560) (lf 810734803673841694) (lf 15571075166) (lf 10625756967207516225560)) (node (lf 68723570810925) (lf 1026916379263352860) (lf 68723570810925) (lf 68723570810925)) (node (lf 15772459235) (lf 1112510064575086618) (lf 15772459235) (lf 15772459235)) (node (lf 9445881521099734106334) (lf 9445732842930482954254) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597587) (lf 3359007) (lf 792718200034115610) (lf 1597587)) (node (lf 32438747504683) (lf 1080981571400237142) (lf 32438747504683) (lf 32438747504683)) (node (lf 827477) (lf 7896071249239915102252) (lf 827477) (lf 827477)) (node (lf 132507057823917) (lf 14764925020) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7822230218758660702340) (lf 3342685) (lf 8781496943784004911136) (lf 7822230218758660702340)) (node (lf 62126769446957) (lf 131952670539816) (lf 62126769446957) (lf 62126769446957)) (node (lf 134155184283796) (lf 8855446078252865290324) (lf 134155184283796) (lf 134155184283796)) (node (lf 1007667) (lf 738678308946083872) (lf 1007667) (lf 1007667))) (node (node (lf 1302559) (lf 14228217940) (lf 1071977664975962154) (lf 1302559)) (node (lf 8120639541) (lf 139654889193596) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232471756) (lf 78068748468238) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 16980599003) (lf 6493947546356924235790) (lf 16980599003) (lf 16980599003))) (node (node (lf 15235080355) (lf 954870334661230632) (lf 8781713149551467921500) (lf 15235080355)) (node (lf 139100905971885) (lf 1008922871206674460) (lf 139100905971885) (lf 139100905971885)) (node (lf 134706081112293) (lf 846764694902824992) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889590897) (lf 720657307058569236) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 92919001325701) (lf 3457327) (lf 8707709964190497603610) (lf 92919001325701)) (node (lf 59926672416805) (lf 1117024658312331376) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925315) (lf 8412724198492798189612) (lf 1925315) (lf 1925315)) (node (lf 110621361578709332567834702) (lf 17181892736) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1253401) (lf 3162479) (lf 9445795903220870905888) (lf 1253401)) (node (lf 1080961229026328744) (lf 116559910174766) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 794709) (lf 9372081014206750490710) (lf 794709) (lf 794709)) (node (lf 1859795) (lf 1114154) (lf 1859795) (lf 1859795))) (node (node (lf 88521357582479) (lf 17047249022) (lf 129754184122416) (lf 88521357582479)) (node (lf 1531963) (lf 9150539907251877609496) (lf 1531963) (lf 1531963)) (node (lf 140202699579551) (lf 1153019920428040206) (lf 140202699579551) (lf 140202699579551)) (node (lf 114852565098911132447113276) (lf 9445471634152094990350) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 99517413499013) (lf 878307492130979886) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341855) (lf 7822176178857304195102) (lf 8523341855) (lf 8523341855)) (node (lf 9076870068535266394278) (lf 792723697793630244) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304358969569) (lf 999880487445282836) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1216014783430647814) (lf 3391803) (lf 1062977065743908890) (lf 1216014783430647814)) (node (lf 1433647) (lf 10603446300) (lf 1433647) (lf 1433647)) (node (lf 14966972559) (lf 9150611976940543574062) (lf 14966972559) (lf 14966972559)) (node (lf 9372026984762097385646) (lf 1071986465699643500) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1269787) (lf 3539321) (lf 122056797306916) (lf 1269787)) (node (lf 103916265447589) (lf 116561118134336) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376087635) (lf 78074452795406) (lf 6376087635) (lf 6376087635)) (node (lf 16712114389) (lf 999902480496836668) (lf 16712114389) (lf 16712114389))) (node (node (lf 8191210140077751713934) (lf 1135014318682636312) (lf 15570796604) (lf 8191210140077751713934)) (node (lf 35738222026797) (lf 1026913080728420380) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010313249) (lf 990890334245060628) (lf 70925010313249) (lf 70925010313249)) (node (lf 139104127525053) (lf 103363622961166) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15503532199) (lf 1116994971498381370) (lf 15503532199) (lf 15503532199)) (node (lf 70922862567457) (lf 8412724190796216795166) (lf 70922862567457) (lf 70922862567457)) (node (lf 1117020816129425576) (lf 15569674282) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 9482770506747171569856) (lf 122055723565076) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 1138821) (lf 3326223) (lf 6493974574551758274586) (lf 1138821)) (node (lf 101716705222821) (lf 1008922874092453972) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197728417) (lf 8412499018511429255212) (lf 141300197728417) (lf 141300197728417)) (node (lf 68727060930661) (lf 1071953475719815216) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 46731190542357) (lf 3162443) (lf 6936768493214165762080) (lf 46731190542357)) (node (lf 1071961176731410574) (lf 116558836432926) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6241820693) (lf 9150593972437638709312) (lf 6241820693) (lf 6241820693)) (node (lf 16175177961) (lf 127553282048020) (lf 16175177961) (lf 16175177961))) (node (node (lf 51131384569883) (lf 10604339230) (lf 12616957994) (lf 51131384569883)) (node (lf 1466535) (lf 139653010145376) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441861204) (lf 15570370611) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153058410315284712) (lf 140753058726016) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 123708011454623) (lf 954870333990141982) (lf 15839592556) (lf 123708011454623)) (node (lf 95509714830349899919687708) (lf 864790088797028380) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 15772442787) (lf 127553684004890) (lf 15772442787) (lf 15772442787)) (node (lf 9408965512754617893054) (lf 8781713106670514438158) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074084997) (lf 3211553) (lf 1062934181702877210) (lf 11074084997)) (node (lf 10994736881380184383522) (lf 1144031966183538774) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 876635) (lf 9298023798844391161900) (lf 876635) (lf 876635)) (node (lf 139104127590573) (lf 1900595) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2080579607) (lf 3514795) (lf 129753110380576) (lf 2080579607)) (node (lf 11216124835161333678124) (lf 98967589650476) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 135254360342678) (lf 8855473099850629562452) (lf 135254360342678) (lf 135254360342678)) (node (lf 2023669) (lf 1062937482117349408) (lf 2023669) (lf 2023669))) (node (node (lf 52229017165847) (lf 15033524320) (lf 1071978764487606314) (lf 52229017165847)) (node (lf 8120639529) (lf 6346391613663047041048) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701855) (lf 9529876494) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816699) (lf 8781343811501069385742) (lf 17114816699) (lf 17114816699))) (node (node (lf 55528357437477) (lf 1144021519011135528) (lf 9445804944504986124382) (lf 55528357437477)) (node (lf 1135012671898730668) (lf 1008923970718318620) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1099008067021611234) (lf 990879885126164512) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926889525313) (lf 8117288049742616723476) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 756688309476966532) (lf 3375413) (lf 15570518042) (lf 756688309476966532)) (node (lf 4094009381) (lf 1144046259834699888) (lf 4094009381) (lf 4094009381)) (node (lf 8634058124478226382986) (lf 9371954890327439704108) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 110621361578709332299202606) (lf 1062970470351863900) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 84122774184073) (lf 3342703) (lf 990882084149346340) (lf 84122774184073)) (node (lf 434227) (lf 136351119769646) (lf 434227) (lf 434227)) (node (lf 696345) (lf 9372081023002843512934) (lf 696345) (lf 696345)) (node (lf 2007157) (lf 129751499767850) (lf 2007157) (lf 2007157))) (node (node (lf 122608365609119) (lf 774702708119928856) (lf 1044956071640924208) (lf 122608365609119)) (node (lf 94905178124558541550665754) (lf 9150593950447406153752) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918371161129118) (lf 806229005626982420) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224768189) (lf 999877188910399502) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 8412526040113757855906) (lf 1116999921649516590) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114341567) (lf 7822194193255813709854) (lf 17114341567) (lf 17114341567)) (node (lf 136904835916005) (lf 16577232932) (lf 136904835916005) (lf 136904835916005)) (node (lf 141304358772929) (lf 6936768486617095995412) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 927837190347636870) (lf 3522875) (lf 9445804907121590779930) (lf 927837190347636870)) (node (lf 61026184060967) (lf 12080021532) (lf 61026184060967) (lf 61026184060967)) (node (lf 15034073292) (lf 9372080992216517935150) (lf 15034073292) (lf 15034073292)) (node (lf 62129856946225) (lf 846754804398522382) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10404368998033204142098) (lf 3391869) (lf 140748495257636) (lf 10404368998033204142098)) (node (lf 134702859460773) (lf 136352327729216) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967087323) (lf 81372988235796) (lf 14967087323) (lf 14967087323)) (node (lf 16980549813) (lf 14899282014) (lf 16980549813) (lf 16980549813))) (node (node (lf 53328528793629) (lf 107214463729692) (lf 8191345264005464424508) (lf 53328528793629)) (node (lf 33539064504349) (lf 837764092583575580) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025212065) (lf 1153057304226037780) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445872513899808129212) (lf 15570419726) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15503581351) (lf 1144021520219095098) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228421268288241712) (lf 9372080983420424912926) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449976939) (lf 130853897093162) (lf 7449976939) (lf 7449976939)) (node (lf 3162371) (lf 140747421515796) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3326229) (lf 1044923084815204378) (lf 1138823)) (node (lf 128105521160357) (lf 1080980471888609364) (lf 128105521160357) (lf 128105521160357)) (node (lf 7121298999747529801888) (lf 7084360466799689891884) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 13429788193594314408036) (lf 990895278289027123) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10182981059645553156114) (lf 3342667) (lf 1044931881311010848) (lf 10182981059645553156114)) (node (lf 26941189365801) (lf 131951999451166) (lf 26941189365801) (lf 26941189365801)) (node (lf 6241820693) (lf 9372062987713613070400) (lf 6241820693) (lf 6241820693)) (node (lf 17248952553) (lf 84671522488346) (lf 17248952553) (lf 17248952553))) (node (node (lf 4093911069) (lf 13087637548) (lf 14764703786) (lf 4093911069)) (node (lf 2023615) (lf 138553766936676) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441811996) (lf 129754385678444) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1153058410315186360) (lf 5682263785514463297550) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 123158188531870) (lf 1116979578335592478) (lf 140753327095916) (lf 123158188531870)) (node (lf 106115557187757) (lf 1008908577555300380) (lf 106115557187757) (lf 106115557187757)) (node (lf 6778806309) (lf 1153006175592538138) (lf 6778806309) (lf 6778806309)) (node (lf 70927023841377) (lf 6051225691885624573972) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2617368583) (lf 3375401) (lf 8117360110635189665818) (lf 2617368583)) (node (lf 3288703019) (lf 1135030264486920288) (lf 3288703019) (lf 3288703019)) (node (lf 1794253) (lf 8486457131592242069548) (lf 1794253) (lf 1794253)) (node (lf 9298240007368015970476) (lf 15839158380) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10671562903) (lf 3408231) (lf 1044956070567182368) (lf 10671562903)) (node (lf 132503030849709) (lf 117659287601196) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120885333) (lf 9298239993616737894484) (lf 8120885333) (lf 8120885333)) (node (lf 2007219) (lf 11006967844) (lf 2007219) (lf 2007219))) (node (node (lf 52228882915343) (lf 15436636262) (lf 103365904662576) (lf 52228882915343)) (node (lf 12416622745) (lf 8264916047727113371672) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424664186910) (lf 999877188910473230) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 2072701) (lf 1044923084009897998) (lf 2072701) (lf 2072701))) (node (node (lf 10773348927599370608674) (lf 864785695783780396) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362592315) (lf 1135030259721961500) (lf 4362592315) (lf 4362592315)) (node (lf 1099008066820260004) (lf 127555362619424) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926620958785) (lf 6493992585651732906004) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1269899) (lf 3506485) (lf 8191345245313766752282) (lf 1269899)) (node (lf 130304007577765) (lf 1144050657881211000) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 9298239971626505338924) (lf 1695823) (lf 1695823)) (node (lf 140203907735759) (lf 1112519964609069148) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 101715094446217) (lf 3473779) (lf 1071946878649974820) (lf 101715094446217)) (node (lf 1482931) (lf 116560312827956) (lf 1482931) (lf 1482931)) (node (lf 8120967193) (lf 9372081032898448162936) (lf 8120967193) (lf 8120967193)) (node (lf 8121131061) (lf 990888684172312624) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606218076303) (lf 864774700667502616) (lf 1044957171152568368) (lf 122606218076303)) (node (lf 138001394393243) (lf 1008893184392282140) (lf 138001394393243) (lf 138001394393243)) (node (lf 6510338141) (lf 81367283351572) (lf 6510338141) (lf 6510338141)) (node (lf 141304224719085) (lf 1152999578522697742) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8412526040113757855876) (lf 963877534721294388) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819226783) (lf 9297942726354516951070) (lf 12819226783) (lf 12819226783)) (node (lf 136904835915945) (lf 96760446189610) (lf 136904835915945) (lf 136904835915945)) (node (lf 141304224686305) (lf 1044931880505704468) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1543675923) (lf 3350935) (lf 8117306070738196004896) (lf 1543675923)) (node (lf 61026049810447) (lf 15033171996) (lf 61026049810447) (lf 61026049810447)) (node (lf 16107962572) (lf 7896161325630509187124) (lf 16107962572) (lf 16107962572)) (node (lf 13577380161132323242032) (lf 127552879394830) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 981871590588432522) (lf 3539325) (lf 8781641061171104284708) (lf 981871590588432522)) (node (lf 9002857885867424759972) (lf 123159530176596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070931) (lf 9127223338) (lf 14967070931) (lf 14967070931)) (node (lf 991351) (lf 17180983424) (lf 991351) (lf 991351))) (node (node (lf 35736342732825) (lf 123158389325852) (lf 1044957171957874748) (lf 35736342732825)) (node (lf 68723570860061) (lf 1008900880973791260) (lf 68723570860061) (lf 68723570860061)) (node (lf 17248821469) (lf 792718200235491354) (lf 17248821469) (lf 17248821469)) (node (lf 70927023824991) (lf 8191345238716696985614) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 26940786663461) (lf 1008911878976176192) (lf 26940786663461) (lf 26940786663461)) (node (lf 96718788228420168508112928) (lf 9297942731852075089960) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 7449960491) (lf 1112492473865175088) (lf 7449960491) (lf 7449960491)) (node (lf 3547567) (lf 8781641052375011262484) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3277083) (lf 6493992588950267789338) (lf 1204363)) (node (lf 128104984289417) (lf 1135023667417153620) (lf 128104984289417) (lf 128104984289417)) (node (lf 9445602264933327044768) (lf 7822257251347178405932) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13429788193594314358828) (lf 135805256826940) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 117110136316053) (lf 3195229) (lf 103364830920736) (lf 117110136316053)) (node (lf 62125695688745) (lf 94569274638376) (lf 62125695688745) (lf 62125695688745)) (node (lf 120960574963860) (lf 9150548947436481200212) (lf 120960574963860) (lf 120960574963860)) (node (lf 9445818464107210014896) (lf 999883788799164442) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 6241361941) (lf 12483387450) (lf 15972810794) (lf 6241361941)) (node (lf 9076653869361316282518) (lf 136355548954736) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1008927827197329612) (lf 693632411363393550) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 8389615675) (lf 8707529813608332689422) (lf 8389615675) (lf 8389615675))) (node (node (lf 2885984291) (lf 774711504212951080) (lf 8781650099156684619868) (lf 2885984291)) (node (lf 139100906021037) (lf 954868679756480540) (lf 139100906021037) (lf 139100906021037)) (node (lf 13134604257418382426148) (lf 87964353118240) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 70927023808577) (lf 8117261028144852451348) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 10134610055) (lf 3195179) (lf 8781442897289941483546) (lf 10134610055)) (node (lf 4094009387) (lf 1135032463510175844) (lf 4094009387) (lf 4094009387)) (node (lf 1794255) (lf 9371900847131911159852) (lf 1794255) (lf 1794255)) (node (lf 69826572574823) (lf 16577839214) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14429642899) (lf 3195245) (lf 1044957170078826528) (lf 14429642899)) (node (lf 132503030833321) (lf 138550008840236) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510272537) (lf 9372081013107238862932) (lf 6510272537) (lf 6510272537)) (node (lf 2023603) (lf 1071946880395362340) (lf 2023603) (lf 2023603))) (node (node (lf 88521357615255) (lf 16644595832) (lf 9445579739234849751088) (lf 88521357615255)) (node (lf 16711688377) (lf 8265006119719660945432) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862871) (lf 135805256450062) (lf 140202833862871) (lf 140202833862871)) (node (lf 68726792364093) (lf 90169483231246) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 125906229436579) (lf 1026927928967725100) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228341807) (lf 1135039055815114780) (lf 4228341807) (lf 4228341807)) (node (lf 1612353544697692198) (lf 1153009474127421472) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 141304359002353) (lf 9445471637450629873684) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 17985536028) (lf 3473719) (lf 1044957169676173338) (lf 17985536028)) (node (lf 129754184655012) (lf 94568200896536) (lf 129754184655012) (lf 129754184655012)) (node (lf 1827023) (lf 9372080991117006307372) (lf 1827023) (lf 1827023)) (node (lf 9372026984762366017742) (lf 129757942800492) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 828750302635278484) (lf 3408249) (lf 8707655926492527198244) (lf 828750302635278484)) (node (lf 1482805) (lf 131953878499386) (lf 1482805) (lf 1482805)) (node (lf 6376104027) (lf 135801497608240) (lf 6376104027) (lf 6376104027)) (node (lf 7852564533) (lf 1071953477465129008) (lf 7852564533) (lf 7852564533))) (node (node (lf 8191075032088930599054) (lf 1008889888743620632) (lf 1071984266475061296) (lf 8191075032088930599054)) (node (lf 1126003273486450842) (lf 774711497837576220) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510338081) (lf 1112492471986126868) (lf 6510338081) (lf 6510338081)) (node (lf 141304224522429) (lf 8191147080333092323342) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6912598055) (lf 1116999922052169780) (lf 6912598055) (lf 6912598055)) (node (lf 35738356162593) (lf 8855392005370522796062) (lf 35738356162593) (lf 35738356162593)) (node (lf 136905372803241) (lf 1466410) (lf 136905372803241) (lf 136905372803241)) (node (lf 141303956250817) (lf 8117414150532183326740) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 10134659219) (lf 3522881) (lf 9445471644047699640352) (lf 10134659219)) (node (lf 105015240155279) (lf 16912449564) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698602707) (lf 8855392020763685584954) (lf 14698602707) (lf 14698602707)) (node (lf 132507192107185) (lf 693635715602530324) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 18143888236565) (lf 3441023) (lf 1071984265669754916) (lf 18143888236565)) (node (lf 417815) (lf 136353669906516) (lf 417815) (lf 417815)) (node (lf 16846119067) (lf 1114163) (lf 16846119067) (lf 16846119067)) (node (lf 2040055) (lf 1071977666720940124) (lf 2040055) (lf 2040055))) (node (node (lf 10625612834976808796184) (lf 136352529055772) (lf 15571058780) (lf 10625612834976808796184)) (node (lf 35738221912093) (lf 1135001672419213340) (lf 35738221912093) (lf 35738221912093)) (node (lf 1153045214564941984) (lf 1112492472388780058) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 115457138711704186634616894) (lf 9445723835731228196878) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1333096279248805926) (lf 1080971125838446656) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 106115691323553) (lf 8486457129393218813992) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906726115) (lf 990888681219186736) (lf 15906726115) (lf 15906726115)) (node (lf 3244301) (lf 9445732846229017837588) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 286739) (lf 3211535) (lf 9445804903823055896596) (lf 286739)) (node (lf 97318121824393) (lf 1144019867797536832) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197728441) (lf 9298239969427482083368) (lf 141300197728441) (lf 141300197728441)) (node (lf 1941613) (lf 127555362750512) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 3260741) (lf 127554086584352) (lf 7748434236364146507923)) (node (lf 855780697969049742) (lf 98966650126366) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 696403) (lf 8265096213702441074752) (lf 696403) (lf 696403)) (node (lf 141303419363505) (lf 9933226004) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 51129237069845) (lf 13087473688) (lf 127555160375338) (lf 51129237069845)) (node (lf 1515671) (lf 125359358771296) (lf 1515671) (lf 1515671)) (node (lf 53332555767837) (lf 120955406835804) (lf 53332555767837) (lf 53332555767837)) (node (lf 13872528070710259515448) (lf 1153043559525384286) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10625756967207516209176) (lf 878300893987373086) (lf 129757271130206) (lf 10625756967207516209176)) (node (lf 68723570745373) (lf 1080959575597105180) (lf 68723570745373) (lf 68723570745373)) (node (lf 15369789603) (lf 999883785980239898) (lf 15369789603) (lf 15369789603)) (node (lf 9445881521099734106302) (lf 1062977064938602510) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597603) (lf 3408159) (lf 846761396367867930) (lf 1597603)) (node (lf 10994520702001000833058) (lf 1117010364661170262) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 21744091220) (lf 8412580083304722071596) (lf 21744091220) (lf 21744091220)) (node (lf 139104396091597) (lf 16577691740) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 954862087049461892) (lf 3162463) (lf 120957017227296) (lf 954862087049461892)) (node (lf 62126769446953) (lf 136350717116456) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761367) (lf 9150593983432754987092) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 87970057371680) (lf 811059) (lf 811059))) (node (node (lf 18144022454295) (lf 14228676692) (lf 1153042459476590634) (lf 18144022454295)) (node (lf 4362543145) (lf 864774695634042904) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 98415820488718) (lf 1826911) (lf 1826911)) (node (lf 16980598971) (lf 84671925010446) (lf 16980598971) (lf 16980598971))) (node (node (lf 1017911383462019235) (lf 1026927928699289640) (lf 9445795936206219739228) (lf 1017911383462019235)) (node (lf 864795044787683500) (lf 1080980466318344220) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 130307766132901) (lf 10737836064) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926889590881) (lf 6493974571253223391252) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 756688309476966532) (lf 3178801) (lf 8781496940485470027802) (lf 756688309476966532)) (node (lf 4094042157) (lf 1117024662070427760) (lf 4094042157) (lf 4094042157)) (node (lf 1925339) (lf 8855446056262632734764) (lf 1925339) (lf 1925339)) (node (lf 110621361578709332567834670) (lf 999920075568562268) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 2214797333) (lf 3211631) (lf 792723697592254500) (lf 2214797333)) (node (lf 1080969475564880040) (lf 123156980039726) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8120967253) (lf 9372063005305799114848) (lf 8120967253) (lf 8120967253)) (node (lf 1859763) (lf 120955406614570) (lf 1859763) (lf 1859763))) (node (node (lf 122606352326807) (lf 107212584484888) (lf 130853695766576) (lf 122606352326807)) (node (lf 33539064422427) (lf 8265105198911463276568) (lf 33539064422427) (lf 33539064422427)) (node (lf 9371954918371161194702) (lf 1152999578523328526) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 114852675792886373586534460) (lf 792711602964348942) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 125906229502117) (lf 954870335063883822) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575611) (lf 8264898036627138740254) (lf 12953575611) (lf 12953575611)) (node (lf 1108013067185963174) (lf 846766893926080548) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 141304358969537) (lf 1062930883167993876) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1216014783430770703) (lf 3440955) (lf 1071984264998666266) (lf 1216014783430770703)) (node (lf 26941189349391) (lf 11274616860) (lf 26941189349391) (lf 26941189349391)) (node (lf 16040714383) (lf 9371972905825460846638) (lf 16040714383) (lf 16040714383)) (node (lf 9372022478413690945710) (lf 693632417067646990) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 32437673631771) (lf 3187075) (lf 15570599972) (lf 32437673631771)) (node (lf 103916265447573) (lf 117660629778496) (lf 103916265447573) (lf 103916265447573)) (node (lf 8255168603) (lf 98415821258766) (lf 8255168603) (lf 8255168603)) (node (lf 16712114357) (lf 127555966402620) (lf 16712114357) (lf 16712114357))) (node (node (lf 1318945) (lf 1144021517937393688) (lf 129754989428796) (lf 1318945)) (node (lf 35738222026781) (lf 1080956277062172700) (lf 35738222026781) (lf 35738222026781)) (node (lf 8657838113) (lf 1112510064172433428) (lf 8657838113) (lf 8657838113)) (node (lf 9445872513900345131228) (lf 1044938477172916238) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11745419427) (lf 1116999922454822970) (lf 11745419427) (lf 11745419427)) (node (lf 35737953509409) (lf 9298194927933650157598) (lf 35737953509409) (lf 35737953509409)) (node (lf 1117024664621465768) (lf 15570722858) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 9482770506746634698944) (lf 15570468884) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 6936696432321592819738) (lf 1204357)) (node (lf 97318121808009) (lf 1008922877850550356) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115288670369) (lf 8855220876281263800364) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129722662957) (lf 1112519961656279088) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 46732801155093) (lf 3195211) (lf 96767761055776) (lf 46732801155093)) (node (lf 8781505959783715618958) (lf 117658348077086) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 958549) (lf 9150666030031676768320) (lf 958549) (lf 958549)) (node (lf 132507057856689) (lf 1062930885047582740) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214830101) (lf 13087522846) (lf 990895278289027114) (lf 2214830101)) (node (lf 1466519) (lf 126459138850916) (lf 1466519) (lf 1466519)) (node (lf 12839366271999406669852) (lf 15570722952) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445854497302812360888) (lf 1071986462813962348) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 123708011454617) (lf 963857191004717086) (lf 15973810286) (lf 123708011454617)) (node (lf 95509714830349899919622172) (lf 954862082686615580) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8634112179769926238370) (lf 127555362570266) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 2105473) (lf 9445795893325266255886) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074183301) (lf 3277089) (lf 1071941381091835930) (lf 11074183301)) (node (lf 10994736881380318601250) (lf 1080987068958376032) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 181426532859982) (lf 7896161321232462676012) (lf 181426532859982) (lf 181426532859982)) (node (lf 9298240007368016167116) (lf 1900723) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5838675991) (lf 3375461) (lf 130852622024736) (lf 5838675991)) (node (lf 11216124835161333661736) (lf 102266124582956) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 135254830145686) (lf 9150621005030519259220) (lf 135254830145686) (lf 135254830145686)) (node (lf 2056437) (lf 90169080627236) (lf 2056437) (lf 2056437))) (node (node (lf 34636831121423) (lf 15033983072) (lf 129757942218794) (lf 34636831121423)) (node (lf 8120639513) (lf 6420241640352802766872) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451359) (lf 12013649934) (lf 69825364451359) (lf 69825364451359)) (node (lf 16846250171) (lf 9445426598155821203470) (lf 16846250171) (lf 16846250171))) (node (node (lf 55528894308389) (lf 783720902490964012) (lf 1071986469256413292) (lf 55528894308389)) (node (lf 1135011022429913260) (lf 1144031961552699420) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9003074085041039229092) (lf 990890335050367008) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70926889394241) (lf 1044923084412551188) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 92369178402950) (lf 3391797) (lf 129752707727386) (lf 92369178402950)) (node (lf 7315234853) (lf 1135043454868357240) (lf 7315234853) (lf 7315234853)) (node (lf 1810637) (lf 8486529189186280128556) (lf 1810637) (lf 1810637)) (node (lf 140203907735787) (lf 1112518865097424988) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 88520954929289) (lf 3457393) (lf 999889283538305060) (lf 88520954929289)) (node (lf 483379) (lf 138550143057966) (lf 483379) (lf 483379)) (node (lf 8120868889) (lf 9298276037806919712880) (lf 8120868889) (lf 8120868889)) (node (lf 8389599349) (lf 130851011412010) (lf 8389599349) (lf 8389599349))) (node (node (lf 87421577519247) (lf 878296495538143256) (lf 8707854091473201627184) (lf 87421577519247)) (node (lf 94905178124557991190806554) (lf 9150666008041444212760) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9371954918370892693662) (lf 720657307662549012) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139105067180253) (lf 127552878624782) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8412490009117514285188) (lf 1135014320159031342) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325103) (lf 7895981169550786134046) (lf 12819325103) (lf 12819325103)) (node (lf 128108608659625) (lf 990882084149420068) (lf 128108608659625) (lf 128108608659625)) (node (lf 141304224751857) (lf 96766955749396) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 927837191354310794) (lf 3277117) (lf 738678302637850656) (lf 927837191354310794)) (node (lf 34637904994319) (lf 12885426204) (lf 34637904994319) (lf 34637904994319)) (node (lf 16107815116) (lf 7084387492795500675124) (lf 16107815116) (lf 16107815116)) (node (lf 70926084202545) (lf 9530572814) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10404369013426501156891) (lf 3416479) (lf 8191345250811324891172) (lf 10404369013426501156891)) (node (lf 134702859460757) (lf 138551351017536) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832853203) (lf 135800021909530) (lf 14832853203) (lf 14832853203)) (node (lf 16443547861) (lf 1900680) (lf 16443547861) (lf 16443547861))) (node (node (lf 35736342749209) (lf 116561319460892) (lf 1044956072446230588) (lf 35736342749209)) (node (lf 68723570860085) (lf 864785690750451740) (lf 68723570860085) (lf 68723570860085)) (node (lf 17248821471) (lf 720660606197432346) (lf 17248821471) (lf 17248821471)) (node (lf 9335178535360133824700) (lf 129751902421006) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15503515783) (lf 954870336271843392) (lf 15503515783) (lf 15503515783)) (node (lf 96718788228421268288241696) (lf 7822194198753371848744) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742763) (lf 135805658841130) (lf 7315742763) (lf 7315742763)) (node (lf 3227907) (lf 8191345242015231868948) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 8707583863400931000346) (lf 1204359)) (node (lf 128104447385737) (lf 1117009265149542484) (lf 128104447385737) (lf 128104447385737)) (node (lf 9445602264933595545776) (lf 8264952087519248678956) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13429734148749317144620) (lf 1112510066856788028) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10182981059645553180693) (lf 3227993) (lf 8707655924293503942688) (lf 10182981059645553180693)) (node (lf 35737416622125) (lf 136350046027806) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330785941) (lf 8265105231896812109908) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303419314353) (lf 792718205939744794) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 6241394717) (lf 11678081070) (lf 14898937898) (lf 6241394717)) (node (lf 1368215) (lf 139653278580836) (lf 1368215) (lf 1368215)) (node (lf 123709890978005) (lf 130853897306222) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056315) (lf 81373390077966) (lf 2056315) (lf 2056315))) (node (node (lf 1008911880453079192) (lf 1116999920575774750) (lf 140753461313646) (lf 1008911880453079192)) (node (lf 139101174472891) (lf 1026922976333217820) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852630117) (lf 1153019921233346586) (lf 7852630117) (lf 7852630117)) (node (lf 70927023841345) (lf 6493947549655459119124) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9597689991) (lf 3408169) (lf 8191147086930162090010) (lf 9597689991)) (node (lf 59926672416811) (lf 1144037459983581280) (lf 59926672416811) (lf 59926672416811)) (node (lf 1925325) (lf 8855392013067104190508) (lf 1925325) (lf 1925325)) (node (lf 9298226494919463764140) (lf 16577822828) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10268893319) (lf 3457383) (lf 8707854082677108604960) (lf 10268893319)) (node (lf 106114751783081) (lf 123156845821996) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839167513) (lf 9372026969911710318676) (lf 5839167513) (lf 5839167513)) (node (lf 2056439) (lf 990882087102545956) (lf 2056439) (lf 2056439))) (node (node (lf 52228882882575) (lf 16107266160) (lf 8117414165925346115632) (lf 52228882882575)) (node (lf 16711622837) (lf 9150359763266782461976) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664121374) (lf 999897533097164814) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889492573) (lf 8707583856803861233678) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 95119098552483) (lf 878307491996762156) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362592303) (lf 1144037459110920220) (lf 4362592303) (lf 4362592303)) (node (lf 1099008067021611172) (lf 135805256597536) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 70926084087873) (lf 8117306064141126238228) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 2195484) (lf 3359031) (lf 1044956070164529178) (lf 2195484)) (node (lf 130304812916909) (lf 1144052853146370172) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449862223) (lf 9372026947921477763116) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735727) (lf 135805257105502) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 101715631349897) (lf 3506547) (lf 96768029491236) (lf 101715631349897)) (node (lf 1532083) (lf 116560715481146) (lf 1532083) (lf 1532083)) (node (lf 991257) (lf 135799215906830) (lf 991257) (lf 991257)) (node (lf 8389566565) (lf 999895883427070000) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606218043535) (lf 878307490654584856) (lf 8707863098672456384560) (lf 122606218043535)) (node (lf 855787295844221082) (lf 1080950779503951900) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 70925010329693) (lf 792714901700608020) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719037) (lf 6936768483318561112078) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1368103) (lf 1008905281906409524) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 8855301933377975222302) (lf 17114325167) (lf 17114325167)) (node (lf 136905372803301) (lf 98418102239274) (lf 136905372803301) (lf 136905372803301)) (node (lf 141304224686273) (lf 8707655917696434176020) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1812111379) (lf 3375425) (lf 8191093047033168429088) (lf 1812111379)) (node (lf 91277957943850287122169894) (lf 15301640220) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430150867) (lf 8265096207105371308084) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107241) (lf 1062927586512699406) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 981886983952621706) (lf 3359103) (lf 9445723847825856102436) (lf 981886983952621706)) (node (lf 9002857885867424759956) (lf 125358553464916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16846151899) (lf 12013600810) (lf 16846151899) (lf 16846151899)) (node (lf 1040503) (lf 999920072682881116) (lf 1040503) (lf 1040503))) (node (node (lf 53328528777241) (lf 125357412614172) (lf 1062977068025610300) (lf 53328528777241)) (node (lf 35738221977645) (lf 1026915279751708700) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101304993) (lf 1112485875318915098) (lf 15101304993) (lf 15101304993)) (node (lf 70927023726687) (lf 1044956069359222798) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 31339370061861) (lf 1026927930309902400) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115691421873) (lf 7822257249148155150376) (lf 106115691421873) (lf 106115691421873)) (node (lf 7181459499) (lf 11811577904) (lf 7181459499) (lf 7181459499)) (node (lf 3383707) (lf 9445723839029763080212) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335435) (lf 3326235) (lf 8117306067439661121562) (lf 1335435)) (node (lf 128105521160329) (lf 1144030866671910996) (lf 128105521160329) (lf 128105521160329)) (node (lf 9445602263833815416992) (lf 8264979109117012951084) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 139104396091627) (lf 1071960072789655603) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 810731505810817156) (lf 3244381) (lf 8117414157129253093408) (lf 810731505810817156)) (node (lf 62126769446959) (lf 95668786282536) (lf 62126769446959) (lf 62126769446959)) (node (lf 1098999269653364884) (lf 9298122900026426048596) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1007733) (lf 127553684701210) (lf 1007733) (lf 1007733))) (node (node (lf 51131384569877) (lf 13087752250) (lf 17180917802) (lf 51131384569877)) (node (lf 4362543157) (lf 138554572243056) (lf 4362543157) (lf 4362543157)) (node (lf 1135030266232520916) (lf 806229005224329230) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8523833403) (lf 8781316789903305113614) (lf 8523833403) (lf 8523833403))) (node (node (lf 2886000675) (lf 783718703467708456) (lf 1062977070173093980) (lf 2886000675)) (node (lf 106115557138605) (lf 1008911876090232860) (lf 106115557138605) (lf 106115557138605)) (node (lf 130307766132963) (lf 135800423792672) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023743073) (lf 8707556838504631844884) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 11208351879) (lf 3244331) (lf 9445525683944693301274) (lf 11208351879)) (node (lf 59927477723179) (lf 1144039662764933220) (lf 59927477723179) (lf 59927477723179)) (node (lf 1925327) (lf 8265105209906579554348) (lf 1925327) (lf 1925327)) (node (lf 62129856897071) (lf 17180917811) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10671546503) (lf 3244397) (lf 8707863089876363362336) (lf 10671546503)) (node (lf 132504104607917) (lf 139649520484396) (lf 132504104607917) (lf 132504104607917)) (node (lf 991319) (lf 9150593984532266614870) (lf 991319) (lf 991319)) (node (lf 2056419) (lf 1153011673688178724) (lf 2056419) (lf 2056419))) (node (node (lf 88521357615247) (lf 16912572540) (lf 120958090969136) (lf 88521357615247)) (node (lf 12416524441) (lf 7896161310237346398232) (lf 12416524441) (lf 12416524441)) (node (lf 123710025162911) (lf 1062947927880466446) (lf 123710025162911) (lf 123710025162911)) (node (lf 114852675792889672658419804) (lf 8191093037137563779086) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 99517413531813) (lf 1035935128222482476) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228341791) (lf 1144046255204073500) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777123) (lf 1153057305031344160) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304359002337) (lf 792714901499232276) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1171471) (lf 3506487) (lf 8707863086577828479002) (lf 1171471)) (node (lf 129754989985965) (lf 95667712540696) (lf 129754989985965) (lf 129754989985965)) (node (lf 1958095) (lf 8412580084404233699374) (lf 1958095) (lf 1958095)) (node (lf 9372026984762366017710) (lf 130857454428270) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 828746454143238280) (lf 3424633) (lf 8117414159328276348964) (lf 828746454143238280)) (node (lf 33538661720085) (lf 136351925076026) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241869907) (lf 135802302988339) (lf 6241869907) (lf 6241869907)) (node (lf 7852433461) (lf 1153018270757945392) (lf 7852433461) (lf 7852433461))) (node (node (lf 8191210140627843104918) (lf 1026927927625547800) (lf 9445795912016963928112) (lf 8191210140627843104918)) (node (lf 1126004372998078618) (lf 783718697226534940) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329633) (lf 9932529684) (lf 70925010329633) (lf 70925010329633)) (node (lf 139104664527069) (lf 1044931880103051278) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 11342766243) (lf 1144021519816441908) (lf 11342766243) (lf 11342766243)) (node (lf 70922862583857) (lf 9150539910550412492830) (lf 70922862583857) (lf 70922862583857)) (node (lf 1117024664621465828) (lf 120952453488682) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 141303956119745) (lf 1044938477575569428) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 10403094675) (lf 3547567) (lf 792721498568998944) (lf 10403094675)) (node (lf 131404458762415) (lf 17046683676) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 9150539925943575281722) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363561) (lf 720657313366802452) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2214830107) (lf 3473791) (lf 846773490995822634) (lf 2214830107)) (node (lf 93696104730989123072213014) (lf 138552693194836) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9224371956933029675162) (lf 1466504) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089207) (lf 1153042460013756508) (lf 2089207) (lf 2089207))) (node (node (lf 10625756950164884652056) (lf 138551552344092) (lf 129757136912476) (lf 10625756950164884652056)) (node (lf 68723839311917) (lf 1144008871808172060) (lf 68723839311917) (lf 68723839311917)) (node (lf 6913040483) (lf 10335182874) (lf 6913040483) (lf 6913040483)) (node (lf 141304358887647) (lf 1044957168870866958) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1333096279248805924) (lf 1116998270033264704) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 141300197744817) (lf 8855392010868080934952) (lf 141300197744817) (lf 141300197744817)) (node (lf 16846266603) (lf 990888683031461936) (lf 16846266603) (lf 16846266603)) (node (lf 3260685) (lf 1062977065341255700) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 141839281831942) (lf 3260687) (lf 6051252716781923729434) (lf 141839281831942)) (node (lf 128104984289447) (lf 1144021520621748288) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115557105825) (lf 9372080988917983051816) (lf 106115557105825) (lf 106115557105825)) (node (lf 68726792478821) (lf 1062947930162167856) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1220629) (lf 3293509) (lf 1062937480237760544) (lf 1220629)) (node (lf 1071961176731410598) (lf 102265185058846) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6241820755) (lf 9150539929242110165056) (lf 6241820755) (lf 6241820755)) (node (lf 16175194289) (lf 990873291009523732) (lf 16175194289) (lf 16175194289))) (node (node (lf 4093878299) (lf 1138716) (lf 1062946276330831914) (lf 4093878299)) (node (lf 2023609) (lf 136354475212896) (lf 2023609) (lf 2023609)) (node (lf 68725987057693) (lf 122054918258739) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905641238713) (lf 129757942448236) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 106113677910169) (lf 837756401438113822) (lf 130856782774366) (lf 106113677910169)) (node (lf 95507501207548606221221916) (lf 1135002771930857500) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15772475619) (lf 999897533902471194) (lf 15772475619) (lf 15772475619)) (node (lf 9445881521099733975230) (lf 1071984264193359886) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 10335109146) (lf 7158066364012550996100)) (node (lf 10994736874783114616866) (lf 1117010368419266646) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 745551) (lf 8855301941074556616748) (lf 745551) (lf 745551)) (node (lf 139104396091565) (lf 14898937907) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 954862087250813060) (lf 3211615) (lf 122056528871456) (lf 954862087250813060)) (node (lf 11215908654132681343016) (lf 138549740404776) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 135254830145746) (lf 9371954912317672259668) (lf 135254830145746) (lf 135254830145746)) (node (lf 679987) (lf 10738532384) (lf 679987) (lf 679987))) (node (node (lf 18144022454287) (lf 14362435670) (lf 127558247759914) (lf 18144022454287)) (node (lf 4362543129) (lf 954846689523630104) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701911) (lf 792711603165724686) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816747) (lf 1044919785474965518) (lf 17114816747) (lf 17114816747))) (node (node (lf 1351717) (lf 1116999921246863400) (lf 1062977070307311710) (lf 1351717)) (node (lf 9298023808194401697964) (lf 1117009263874179100) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134705812644005) (lf 12013797408) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926889590849) (lf 6936696429023057936404) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 83572078723204) (lf 3211569) (lf 120956614574106) (lf 83572078723204)) (node (lf 59927477755949) (lf 1135039056821846128) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794187) (lf 9150593961442522431532) (lf 1794187) (lf 1794187)) (node (lf 110620845065368920025317422) (lf 127558113525811) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10330428900450345598996) (lf 3285391) (lf 846766893926006820) (lf 10330428900450345598996)) (node (lf 1080969475564863656) (lf 125356003328046) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6510256153) (lf 9298240003512342544486) (lf 6510256153) (lf 6510256153)) (node (lf 1728691) (lf 122054918258730) (lf 1728691) (lf 1728691))) (node (node (lf 105014166282383) (lf 711652313336627224) (lf 140749300564016) (lf 105014166282383)) (node (lf 67623924883483) (lf 8855401009271242670104) (lf 67623924883483) (lf 67623924883483)) (node (lf 8265145767599913156766) (lf 1153057303823384590) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224768237) (lf 9529802766) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 125906229436549) (lf 1026927929101942830) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575599) (lf 6420241643651337650206) (lf 12953575599) (lf 12953575599)) (node (lf 1108016365720846502) (lf 11006271524) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 141304358904033) (lf 1071938082556952596) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 113811198697607) (lf 3473723) (lf 8781713113267584204826) (lf 113811198697607)) (node (lf 61026184060971) (lf 11543085084) (lf 61026184060971) (lf 61026184060971)) (node (lf 16175079629) (lf 9298239972726016966702) (lf 16175079629) (lf 16175079629)) (node (lf 1974385) (lf 738668413341433870) (lf 1974385) (lf 1974385))) (node (node (lf 50029859676187) (lf 3219847) (lf 129753378816036) (lf 50029859676187)) (node (lf 101716973625493) (lf 123158187999296) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376087579) (lf 135799216603150) (lf 6376087579) (lf 6376087579)) (node (lf 16980549861) (lf 1071960074534895676) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022470681) (lf 107212987154460) (lf 130854501072956) (lf 18144022470681)) (node (lf 68723839311931) (lf 783720896249823260) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101321437) (lf 1071938082557026324) (lf 15101321437) (lf 15101321437)) (node (lf 9445872513900345131196) (lf 120955809267726) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15503515811) (lf 1135009370007896122) (lf 15503515811) (lf 15503515811)) (node (lf 70922862469153) (lf 9150666011339979096094) (lf 70922862469153) (lf 70922862469153)) (node (lf 1117024664621449384) (lf 129754385449002) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 9482770504547611443392) (lf 129752305074196) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 1335429) (lf 3227925) (lf 87971265249306) (lf 1335429)) (node (lf 128104984289445) (lf 1026937276360065108) (lf 128104984289445) (lf 128104984289445)) (node (lf 141300197695665) (lf 9150368781461153497132) (lf 141300197695665) (lf 141300197695665)) (node (lf 68727060930605) (lf 1153018270220443696) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46732801187861) (lf 3260747) (lf 8117360113933724549152) (lf 46732801187861)) (node (lf 1071961176664227982) (lf 123155906297886) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 696341) (lf 9298239982621621616704) (lf 696341) (lf 696341)) (node (lf 17248952557) (lf 1071938084302340116) (lf 17248952557) (lf 17248952557))) (node (node (lf 33537319477269) (lf 13087604776) (lf 127555965780010) (lf 33537319477269)) (node (lf 1564839) (lf 131956697071716) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441861148) (lf 15570370679) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153058410315284664) (lf 1153051256106778732) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 105563922088088) (lf 1008893187278503966) (lf 17181769856) (lf 105563922088088)) (node (lf 95509714816837451367415836) (lf 864793387331960860) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1876069) (lf 1071941381091909658) (lf 1876069) (lf 1876069)) (node (lf 70927023841401) (lf 9445804900524521013262) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1105927) (lf 3227941) (lf 6936768489915630878746) (lf 1105927)) (node (lf 1417261) (lf 1117015862219309152) (lf 1417261) (lf 1417261)) (node (lf 1695949) (lf 8265096202707324796972) (lf 1695949) (lf 1695949)) (node (lf 9298240007368016167084) (lf 1900663) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5838725143) (lf 3391845) (lf 140748226822176) (lf 5838725143)) (node (lf 97318524526761) (lf 105564659515436) (lf 97318524526761) (lf 97318524526761)) (node (lf 6510272597) (lf 9298194957620464107604) (lf 6510272597) (lf 6510272597)) (node (lf 2007267) (lf 792723703497883684) (lf 2007267) (lf 2007267))) (node (node (lf 52229017165839) (lf 15301959780) (lf 130857453862954) (lf 52229017165839)) (node (lf 12953526453) (lf 7084324427007554584600) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418591) (lf 990869989521514510) (lf 69825364418591) (lf 69825364418591)) (node (lf 16846119099) (lf 6493974567954688507918) (lf 16846119099) (lf 16846119099))) (node (node (lf 55528894341157) (lf 878297596391964716) (lf 9445804952201567518828) (lf 55528894341157)) (node (lf 1135012671898681516) (lf 1080987063388209180) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1062977070778040484) (lf 1112510064977739808) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70926621089889) (lf 8707583860102396117012) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 92369178402948) (lf 3424565) (lf 130852219371546) (lf 92369178402948)) (node (lf 7315365933) (lf 1135043458626453624) (lf 7315365933) (lf 7315365933)) (node (lf 1941709) (lf 9150611975841031946284) (lf 1941709) (lf 1941709)) (node (lf 132507192090799) (lf 1071977664975962163) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 88520954912905) (lf 3482023) (lf 127554355019812) (lf 88520954912905)) (node (lf 417827) (lf 139649654702126) (lf 417827) (lf 417827)) (node (lf 991329) (lf 9372063014101892137072) (lf 991329) (lf 991329)) (node (lf 8121131109) (lf 140746616209450) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606218076311) (lf 878297595049787416) (lf 8781641067768174051376) (lf 122606218076311)) (node (lf 105016045559963) (lf 774706000279355420) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371950412022486253726) (lf 738671706172063764) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139105067180221) (lf 1062927584633110542) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8412526037914533249156) (lf 1144021519413788718) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819325087) (lf 8264916051025648255006) (lf 12819325087) (lf 12819325087)) (node (lf 136905372803303) (lf 1112511164757819428) (lf 136905372803303) (lf 136905372803303)) (node (lf 141304224751841) (lf 8117360107336654782484) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 7600842271574514024582) (lf 3309885) (lf 6493992592248802672672) (lf 7600842271574514024582)) (node (lf 61026184060943) (lf 14227767324) (lf 61026184060943) (lf 61026184060943)) (node (lf 131956429406412) (lf 9297996781644673400884) (lf 131956429406412) (lf 131956429406412)) (node (lf 70926084186161) (lf 990869992474640398) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10404369013426366930962) (lf 3441021) (lf 1044956070835617828) (lf 10404369013426366930962)) (node (lf 134702322458773) (lf 139650862661696) (lf 134702322458773) (lf 134702322458773)) (node (lf 16846135515) (lf 90169080700964) (lf 16846135515) (lf 16846135515)) (node (lf 16443547829) (lf 15838806124) (lf 16443547829) (lf 16443547829))) (node (node (lf 53328528793625) (lf 117660831105052) (lf 8707854098070271393852) (lf 53328528793625)) (node (lf 33539064438813) (lf 954857684640038940) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101321377) (lf 738675004706947098) (lf 15101321377) (lf 15101321377)) (node (lf 9445872510601273245884) (lf 130851414065166) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8486285992611741450374) (lf 963875882702389312) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96718788228421268288176160) (lf 8264916056523206393896) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7449960547) (lf 140746078707754) (lf 7449960547) (lf 7449960547)) (node (lf 3318163) (lf 1044956069761875988) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3162395) (lf 8781370839695903424538) (lf 1335431)) (node (lf 101716705222793) (lf 1117009268907638868) (lf 101716705222793) (lf 101716705222793)) (node (lf 9445602264933595545760) (lf 9297969755648862617644) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13429788193594314407980) (lf 999902477677985843) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 99516071190675) (lf 3359067) (lf 8781442900588476366880) (lf 99516071190675)) (node (lf 62125695688749) (lf 138549069316126) (lf 62125695688749) (lf 62125695688749)) (node (lf 134705007206549) (lf 8412679184486756958292) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175145137) (lf 10335879194) (lf 16175145137) (lf 16175145137))) (node (node (lf 51131384602653) (lf 13087653934) (lf 1900586) (lf 51131384602653)) (node (lf 2023591) (lf 136354877866086) (lf 2023591) (lf 2023591)) (node (lf 139103322218709) (lf 130851011485806) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523849851) (lf 8117234003248553295886) (lf 8523849851) (lf 8523849851))) (node (node (lf 123158188531864) (lf 1134993976845107230) (lf 1044957174105358428) (lf 123158188531864)) (node (lf 103916399665325) (lf 1116994970222805020) (lf 103916399665325) (lf 103916399665325)) (node (lf 7315693605) (lf 738678303241830432) (lf 7315693605) (lf 7315693605)) (node (lf 70927023808625) (lf 6936669407425293664276) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 10134560903) (lf 3457321) (lf 1044931880908357658) (lf 10134560903)) (node (lf 3020251173) (lf 1080989267981631588) (lf 3020251173) (lf 3020251173)) (node (lf 1679499) (lf 9150539918246993887276) (lf 1679499) (lf 1679499)) (node (lf 9298240007367613317292) (lf 15972810803) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14429659287) (lf 3539303) (lf 8781641058972081029152) (lf 14429659287)) (node (lf 132503030849705) (lf 131952938975276) (lf 132503030849705) (lf 132503030849705)) (node (lf 794711) (lf 9298276022413756923988) (lf 794711) (lf 794711)) (node (lf 2023651) (lf 999889286357303332) (lf 2023651) (lf 2023651))) (node (node (lf 86441664369572614550798358) (lf 16107724912) (lf 8191201142220318539824) (lf 86441664369572614550798358)) (node (lf 12953526441) (lf 9297933715856727310360) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862875) (lf 127552878698510) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889492541) (lf 8781370833098833657870) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 99517145063587) (lf 954870334929666092) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362592287) (lf 1080989262411497500) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 1112518861070893088) (lf 1892455) (lf 1892455)) (node (lf 116061638510497148122693696) (lf 8191093040436098662420) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 2195500) (lf 3408183) (lf 8707854079378573721626) (lf 2195500)) (node (lf 130304812884133) (lf 1144052856904466556) (lf 130304812884133) (lf 130304812884133)) (node (lf 6375989263) (lf 9298276000423524368428) (lf 6375989263) (lf 6375989263)) (node (lf 140203773485231) (lf 1112519964743286878) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6789122479188201341064) (lf 3252619) (lf 8117360116132747804708) (lf 6789122479188201341064)) (node (lf 1466531) (lf 123157785346106) (lf 1466531) (lf 1466531)) (node (lf 12691900407449786155032) (lf 135800423866400) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 8389566549) (lf 127555161096240) (lf 8389566549) (lf 8389566549))) (node (node (lf 122608365592719) (lf 954870333587488792) (lf 8781650074967428808752) (lf 122608365592719)) (node (lf 1126004373065261234) (lf 1116979577059786780) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690051105) (lf 1112485874916261908) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224653533) (lf 96766553096206) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3154452519) (lf 1026927929504596020) (lf 3154452519) (lf 3154452519)) (node (lf 17114325151) (lf 7896161313535881281566) (lf 17114325151) (lf 17114325151)) (node (lf 132506789388457) (lf 103358119960618) (lf 132506789388457) (lf 132506789388457)) (node (lf 141304224555201) (lf 8781442893991406600212) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 5570207763) (lf 3408193) (lf 1044925284241145888) (lf 5570207763)) (node (lf 97318524477583) (lf 16107044892) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698586323) (lf 9298023806540972556346) (lf 14698586323) (lf 14698586323)) (node (lf 141303419363565) (lf 1071934785767456782) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 981886983751221386) (lf 3383707) (lf 8781650068370359042084) (lf 981886983751221386)) (node (lf 9002839869819446395028) (lf 126458065109076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967070875) (lf 96766150467632) (lf 14967070875) (lf 14967070875)) (node (lf 974951) (lf 127558113886300) (lf 974951) (lf 974951))) (node (node (lf 53330676293661) (lf 131954482479132) (lf 1071984267280367676) (lf 53330676293661)) (node (lf 35738221977629) (lf 1080958476085461020) (lf 35738221977629) (lf 35738221977629)) (node (lf 141302345474209) (lf 846761396367941658) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023595583) (lf 8707854072781503954958) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 10920724719606218145828) (lf 1035935129564659776) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115691421857) (lf 7896161319033439420456) (lf 106115691421857) (lf 106115691421857)) (node (lf 8255266859) (lf 12013928496) (lf 8255266859) (lf 8255266859)) (node (lf 3178765) (lf 1044957169273520148) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597579) (lf 3490077) (lf 8191093043734633545754) (lf 1597579)) (node (lf 6789194545579406164104) (lf 1008923973604081750) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1728707) (lf 9297996777246626889772) (lf 1728707) (lf 1728707)) (node (lf 139104127639781) (lf 14764703795) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 954846693886673028) (lf 3277149) (lf 1044938478380875808) (lf 954846693886673028)) (node (lf 35737416605737) (lf 102265856147496) (lf 35737416605737) (lf 35737416605737)) (node (lf 134154714497172) (lf 9371909876321398472788) (lf 134154714497172) (lf 134154714497172)) (node (lf 958515) (lf 1062934183582466074) (lf 958515) (lf 958515))) (node (node (lf 6241624093) (lf 12886040640) (lf 999920069864292394) (lf 6241624093)) (node (lf 3825639465) (lf 138555109113976) (lf 3825639465) (lf 3825639465)) (node (lf 1135030266232520908) (lf 720654009127665678) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17114833147) (lf 9445399576558056931342) (lf 17114833147) (lf 17114833147))) (node (node (lf 11208532131) (lf 864783496760524840) (lf 1071984269427851356) (lf 11208532131)) (node (lf 139101174472885) (lf 1080969471201902620) (lf 139101174472885) (lf 139101174472885)) (node (lf 128108474425509) (lf 792721498770374688) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023743041) (lf 9445426601454356086804) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 747680011046158471) (lf 3309867) (lf 8117414153830718210074) (lf 747680011046158471)) (node (lf 7315234859) (lf 1117019164512288870) (lf 7315234859) (lf 7315234859)) (node (lf 1695883) (lf 8412679162496524402732) (lf 1695883) (lf 1695883)) (node (lf 69826572574767) (lf 17181335680) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14429708439) (lf 3309933) (lf 1062977066146562080) (lf 14429708439)) (node (lf 132504104607913) (lf 102266258800686) (lf 132504104607913) (lf 132504104607913)) (node (lf 712729) (lf 9371954913417183887446) (lf 712729) (lf 712729)) (node (lf 2056403) (lf 96766150443050) (lf 2056403) (lf 2056403))) (node (node (lf 105014166282395) (lf 16913031292) (lf 122057602613296) (lf 105014166282395)) (node (lf 16711622825) (lf 8265096191712208519192) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862815) (lf 1071955127135223822) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672658419772) (lf 1044925283033186318) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 95119098552453) (lf 1144021519279570988) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341883) (lf 1135043453861691420) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777063) (lf 90163376373796) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304359002305) (lf 9932455956) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1215997190170861574) (lf 3522871) (lf 8781650062872800903194) (lf 1215997190170861574)) (node (lf 129754989961380) (lf 105563317338136) (lf 129754989961380) (lf 129754989961380)) (node (lf 1695887) (lf 8855392014166615818286) (lf 1695887) (lf 1695887)) (node (lf 8855513644349823500462) (lf 135805659840622) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 828750302635278472) (lf 3449251) (lf 8707709969688055742500) (lf 828750302635278472)) (node (lf 93091568025198314593337380) (lf 138550948364346) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8255152219) (lf 2023475) (lf 8255152219) (lf 8255152219)) (node (lf 16980582645) (lf 12617580604) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191210140627843104910) (lf 1080971123154092056) (lf 120958896275516) (lf 8191210140627843104910)) (node (lf 1548349) (lf 864783491727163420) (lf 1548349) (lf 1548349)) (node (lf 8657838173) (lf 9933086740) (lf 8657838173) (lf 8657838173)) (node (lf 139104664527037) (lf 8707655914397899292686) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11745435815) (lf 864793392365174842) (lf 11745435815) (lf 11745435815)) (node (lf 35738221944865) (lf 9298113863140357341214) (lf 35738221944865) (lf 35738221944865)) (node (lf 9150666052579048063144) (lf 122052099334186) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 141303419248833) (lf 8781496937186935144468) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 14161191059) (lf 3178821) (lf 846764694902751264) (lf 14161191059)) (node (lf 131403519221903) (lf 92369580261406) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569875) (lf 9298113878533520130106) (lf 14698569875) (lf 14698569875)) (node (lf 16175194345) (lf 738671711876317204) (lf 16175194345) (lf 16175194345))) (node (node (lf 33537319477275) (lf 3539327) (lf 11811553322) (lf 33537319477275)) (node (lf 1515699) (lf 139652204838996) (lf 1515699) (lf 1515699)) (node (lf 1810525) (lf 1114231) (lf 1810525) (lf 1810525)) (node (lf 2023655) (lf 127558248104030) (lf 2023655) (lf 2023655))) (node (node (lf 87046201075363972919820312) (lf 774706006654812190) (lf 130856648556636) (lf 87046201075363972919820312)) (node (lf 68723839311901) (lf 837765192095219740) (lf 68723839311901) (lf 68723839311901)) (node (lf 7181492323) (lf 12013748250) (lf 7181492323) (lf 7181492323)) (node (lf 141304358756543) (lf 8707863079980758712334) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 97318121824421) (lf 1116999922857476160) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197744801) (lf 9150539916047970631720) (lf 141300197744801) (lf 141300197744801)) (node (lf 16040943843) (lf 1112510066051481648) (lf 16040943843) (lf 16040943843)) (node (lf 3293453) (lf 1071984264596013076) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p30286 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x247a94fc8dd02ca111c21f8edd130e152c946898f0f262662949c3cb0f92106a947c16500a601440ad928ea517111c21b89070a3e4a6a46ed28b11ba247a945d2932516241c0b38902a517111c9458165253e106c1e5831306223b74399843701b6241c94d8521092e1c3c950c9390f1e250294fd28b1dba0cec19c9293251a24e4481878f128214ec94ec4c1124d4a4e949890aa5172374945891ea537014c07e811520654a2e3ee87df0f961e34949890b128224d449c928b0dea0f0c38b86cd0ef623d447c88f711da23a4431929b06aa241c48d837306970b34072834aa5370d7c3a0873f0c1e24441c989071236040494cc2cd06954a4e46e816500a601440ad853d2526249c48f83c90fba056449c80b30982240a949c16511ba261c48f529180a60144940c305060205624c3c05300a24a0246ec16525263b743ca929124a225023e1d2970f1a493c3e1898713260d9c37983290d9a0fac43c88df11ba1c1294bc3b30772261c9278998a5271e3494981651216494494b890302e6241a94bc9410e2e1bd4029816500a2056c29280b302b20ec41e7891b0ef60b341b3890711f223b443180fd06954a5647b88f4a45348a41f5529382464a461ec9256a51f242c946c05300a24a2c81a81271eb54a2e0298051025204bc79152898df60cfc386528789ce04cc07551518622106a84cc70f094540f693f80569dbb241c76e8053207a03f408490990aea4542440c8e711014a160848906a5070f5414252818792106c1828158a36721d48d9527d81d649068e387f6a27702fc7ec4edd9dba241a7ecc47509553b76029903d020e03f40819241227642647ec927d019e3b7293fc80110e6222293ec00b0036065c1cf809ca4f70f4c142831502b149e621b843f08d14906029903d088e10dc28f810922a12d0e02892408a8721ec43e88f2803b0594029801f003a002c009843f00a249e40ad854307ae05645a1892b02f2240a93cc90b02e224aa93bc90b02da240a430c8f710c149d60b88946a4e705b40bc898ea4e30f4c1425257920e495c485526f8ba249aa936c91f12721e6c4a0526b83c61712932c3c724c949a62ce86c8a4cf48ec17052258df60cfc912526583be0ad414252638df6176438652618dce18843b2525f8792106a92ec6fb067e1b7c2ed870ca47b1b9c91e5243866e0f2c15f84148947490c251525b8dd60bda925c5a7039d490e921924aa49f0f4492742e185960b8292cc6fd0e3e1e0a92bc169123d4956169839f065e1bac17a4a4791ee23624fcca470f4e1e8c4fc4a47948e1ec45005253927a1e9c48f48cfa47e07ea41bc8cf106d494602980510a7e056a927c053249b0b54395835c8c4f189c3b5524b940a1ecc51a524990f2491e46f88dca48b05bc4c452438f321e6c4f952418caa0a221aac05305aa0d5291fc837119e238291ec6210ecd48ee42688da82bf02cc1e4815882b7056c188815ea47305f491bc7f9246b239c41552338d7a1d9290dc3d724353e5e7cb81091fb548c637587688fe71fcc43d522fa0aa03f48594355878a0d5290dc05300a202fc90d48b5919e22d2916c6fb0dc248ac181870c91a31bec37283350e191fd63fa88d10d5148ae2c085c4a45321dc426c8ed1099489e395878690ab1fd442a82fc916323dc45852258dbe1c32466c8cf11993e4608a8f90a4471b0418d52218dde0bda90fc6fd07aa1e1c3c486c1243b09e418d4815821203f47d547f18fe2205290dc54302c5483616a86fd0e561b22179c2d305e50bde16982f6a3af01447348ebf04e63b6a78bcf17046e09348834a51949a29443ca89fca1fb093c87e50c58776088c38d8349859a0d2278bd0db047e4312145c71f0f090a26144830f05152cc659a84c5166120464638810999f11d424f476f89e203ca178c2d305e11dae3b786ad0ed516d616a835487e30ed41f882fd23ae21d22d7c6fb241910762d786af0b690386244848f1e2d0366070830501b1106620e8301083132366468ccd0f2a333a90cc7cb07961e1a90bc339030e037a207c40f07fa0c6a45ec8bd1107235c44152158df60cfc38944a394a228bc3d089fc8937126c35884a2a4271ab435f84989087233c4214b43816602c42a38447004d2cfe59f8b43169212bc5a552118136127a907c3410e2548361a08710967f2cf45a284b3167d2cf625c84c51679482e028806aa413090402b9207855248163fc88e7108d20e64728838a4071ff441fc8c7113d1fbe3f7883ea40317e422551ff819e02728fec69108dd47ee0d9888723f322a441851f788ba117c14751f58cf217e4318483b91ce20ea8f9c26f00c547168e2883aa3e3117c23651ef88b615ea8e0d1c100ad47b622e867f08d947ae3458630a3d317cc1338226a3cf1b7c38751e5802e003c8f1c21b0091478619e8220a3bf0ce420d51dd8cd618528edc5ed0c29476617e884b23af23dc42a51d5841a01228e9c83911ca1fda8e8c2150091473e2278679239b117423651cb8fee200e4728802a393033418d51c791ca205a8e2c8e71009470e45f88a90ffd47060d8882f8ff6235c417447388be01aa238c471085e11ca8dfc5030dae1d028dec4610cc546ee37f81e306350d661e8872b06b146e6232806ea36f07ac2e351b5816e12a2103c219040e0c6a8d9c31d06c20faa8d8c57d0b7106fe0da81bf004d) (ReplayFast.packedGroup 6 0x1a243888946802711240058013087e198402389d484e30d544ad8893003a0b6c33a88310fd2287c176827107e33b7449a89e084e30d544ad8893003a0b6c33a88310fd2287c029839700a2058c0648315050a02a4174878d003a01440848f591bfa44046fd90d7046e26cc4a589ad064e09c41f84a1f80a6002c00d8051075202741e780c902c51fa600e82db0cea20c4449895b06aa014c0a587e90d661ab4176835d0751282e0cd91c08fd3007416d86751062224c1aa87e90df61c3c2b88197019e24f449585071da527ce349846e8fd319d400e82db10620d5402881091eb244044f98edd0ae21fa43f18b430efa453c139891493e70d544f048318212423a33ac89306aa007422384370a3e148424b86750ad615a429f8da1106119d621b84470a42224c24b851f06aa014c028815b0aee3b744f9816306260f5c33a49f39dba0d5418c870f13c127be182830102c527869298938930326244cb87a71325224e16d801d088e10dc08481031f9e26047d242db803a111c21b805320160b6c81a88931f2a046c81989718ad6147a449c9f300a6007480589ef00a6256c17682e506aa007480582db206a35d40cb818f0ae214fc418cedd0ceb1c3c93642db80a60144791845712e240cc08d8f9509b6408c224843713c2406c11b819b00ae1ffc40088a910e620c4449842d0bda17cc81c903b13e60b6c0d9858f0c5a19d481b49f380a60074805800b003602744f7c0cf1d292786029895b00a23c8c22b89712066046c7ca84db20460d5417483af045e095c02b9039100217b4439898d912610b24b8c053003a402c22384371301256e00e8447086e014c4b8900b12b626062ba851e92e300744b88107211525c621b844712e2148428f810306aa002c00d80510ad615dc76e81071eaa37cc89b8fcb0266125c929890b127206243878335013925c608481072269256e029897092830f2c20a49358df61c3a481c09d09390d5621b843f08d6240c1aa893d0ade15d40c6818b13023b744ad893508061e443d1894112721bf490c86ad0e1d2606029805113023d6481991490266242a4c0c00b0026011c76e87351302263433c89d5a3ae24524c6c053250a40e24c0c051051219e433f915892f30a244c047138df61c4a4b8d02f023e40ca1aac90308160d5449e891b12b624ac49e8447086e147c483850706e644d24adc3551236014c0c5890712160dcc072902e9207112421f805112b625e44b887df12060a241e38987850a07ac32d4903803a0144797907d089210fc330890292e30074029900b1dba261c4c6841b078a25c4485498d92b625e419d92a1127925e6927925112f2242a4adc01d00a23cbc029900b12b604cc8488927249e25e600e8053201625c648d80e5120d256e00e80511e5e41f4029890b02b6261c3bf89270efa240e48a8273212d057e005801306720cdc022401d920600740b2897112b6057c00e81650f7e249c9474971a516057e0af893d120600740b287d712b7261c4854903803a057c0b2800b00364a34483816b02ce4a6c49e892b120615a428b83390832106c1cf831112b3029406d4927888e10fc2a592750a8900760af801d1279237652388f49177239c45d44a380a2256200ec01d02ca495c94888dd0946014c028844702b610fc2a280bf02b20f3c1d88525124e256c4b884cf13f925c60bb84cf12f1256e4f989e1145e28d438e86f309aa13243bd895b141623d406d809b11ee46cc4ea4927803a059492b929111ba128c76e843f086e1f3423744a38f1a247c25148dd82be24f446e925700a60594028815b0a7a4a4400e89271dba1f3c4a3c939253a240a493c78d24da247e37d91e691bb007492b816500a60144059815902be24f4189815b11ba3b742b4929b120d23763c6817924d91dfe029805124f500763bf8165254649440af801d0f7a15b494689968eff4a8c0b2925124ee247a00ec165003a494437e815f121624f4946853b02f224e425e8926803b3b742b2801d13e505e61a091e682bf23743bf815f13e600743bf88dd02be27cc0b2817924f21ccc2238053087e014451a89710f2a056c94880b302b23b742a283130d2649143f1415f82ca23740bc927900a601444a387c902be25c63bf88dd088e10fc4c7854b2519251e0bc833902ca106c1e5929e8eff287c0bc88dd0e6605942238053087e01444a3815b252202cc0ac83130efe0f249398544928f251c46e8447086e10fc02889710a9611a434182891302156c8ab910304e63d6a4b8c94711ba10dc21f84690f82133c4c9494791ba111c21b843f02e24a342a589ef099e27f43e0846882f3237421b843f128e05e490d8953131a25c450fc5651db925c64a388dd02f2486c4ad898f02ce25c24f7c437087e26363e4846892b344147ae827322b505e646e8179143e12fc4ad417982f212dc4ac4179928e05e42b284d309763b7451287c513dd251e46e8165088e014c21f8051213215140ad928d131a263c25d8946a133426494f88dd02ca111c21b843f24ea152c946898f128e11a43ed84d3132549d60298051079202fc0ac509991ba1ccc0b2844700a610fc028895302b64a442a28701017e4264939c7e30fca1a4c922d2450e2142663808edd2132491635884aa92a7254c4f9927312b5254e922927512a549160bc9244a513176c94452a3803a)) (q (ReplayFast.packedGroup 6 0x13a2216c88f0859222e446842c90bb2244216485b911610b217ec85d05f9216642d82fc90af216417e47ed90ae0bf2003c7ed000d1fae3f5800682f31bec0bc401b8782006a931c6ff24d5490e37f926e85b711f416d428b8dfa0a2a916c33f24c5172e2e5922ca4571bfc91547c98f92490a90cc6fd24311dbe029876ea41f1bec90740f580a603d2078c05301e103de02980f681f3014c07c51b980a246e2037c05100dd1e0e37e878286bb0b541ae435b85aa0d6a3c2c6fd0f0903ce02980f28903107c24047118df61c42386c6fb0e191c2e37d870a8f131bf43c4408585b2021217ac2d305e9171637f85c4a36f1bfc8db45c78dfe171a2e0c6ff0b811636210858c834b0b5c0d2406980a201a2239c05108e546d638091b4894f1c0425344a98e0212a2256c701095901ae232806a8b871aec2e1528f88be23d292ec7cd24b949f6081807524fa016a946c02b23a94a2e18d80d105ce027291ac4ef24694a160678029008d49ee217843b0a3549de13b831a919322a446452758eea1922939c40d24a549b601681cca4a700dc929525787f609f4162525380720c6a863c24d047e431a027c21b009b0134004804e842711342b9846e83a7084c18d41cb83a6003c0e5406b80a200f4140806aa4a3053418d523589da1b224eac21d0635217e17e887d10bd1f9e3f289d50fcd226e91a889aa49f179c2f285810b8d260e21a8982a3cf014427b815323cd403680680fd022a40fa806d09d021240323fcc8e70ff149162b7846aa44f107c225521b849208cc88848c78d2611c245fc053117d0d6616a8358913f227c4638884a42f13ac28d51e781e6005403451d7820e047c82951c18e5200728d9c73b0c2d15c62b884331ea9452690282aaa27715bc2385137806a20c284cc113023e041c808509795de2b9c3cc8aea80db01b432a854aa117158c2874a058d922814210844a89571c0420f84aaa073005c0e6502f8fbe2dda413c8ab104d3f662b0850c8a9b02cc2a64fcb8ace11aa4c1c7e5130619827aec4830a413d562b68012901b239c4064edd8d0611c26fec311082537ce059921696871c0489d4a51818a0242523c67f08d1290e2a28a358e0202fc2554a258ff2239c4158a248127024c407c8d7101d28be0ef8286944b05ec26889fc86af0b541ab4817902e2394414497189d625c250fc7011fb1281630085ff0d9115c60a485709403014403649fd87be0602418c029009515c62b8883093f31e042a549e780560354108804e93c711342ba846a93c31a0c4efc77d0cc1275636f876c93331c941ab499788421b224c9c339082526462aa850e931320e445c498384c60f64155486d918e21b2400c873100120b6463882c9303211c155497f91ce226a4bcc7010955256e275854a929713ac3be85690a95251e37487669217014c03e876e91eb014401a8068917f01f427b80f291431c0437e854e912710cc217887b8e021bf42a245c386161b142e1484f81fa193403a927c9037231c40d48498d0a1982418c77d0a951d2e3a587550d911fa614286648fc707ac14347c384921e2e33a80568f0f128c4504745886210dc381c2d905ae009a33ad1c30c2d194e45488488c9b043402a454d8092011c19e80da8a93050c0a3831a894722a445f43f3867a037a1f8c54d087615221f7c43d088a151a1aac6530c9a112a16dc0bb095109c637e83d1244d007637e878680371c5c37a87910c7e1de2009c68308dd002e1aa801d088e10dc005801b12b60b6c449801305ca0ea404e924f01a20d04418929107e2147c76e86751215004e4ad835f06aa0074028801304e21e341f987031312265c94b899307de21d447b88f509461f643e1899113321bd438b87790c7218fc4bc44a386aa004c00e82db088e10dc251470384e2004c16d8355003a111c21b86750947147c0c9883087e709c400982db06aa1c0c3a283f31312039433a84a313bd1d16138801305b60d544cb80e50cea279c251d24f0fc50fce138878d12b60d7c00e832907e621ec43e88f310f2237c42787030026224c04382db06aa1b3417084a3249e1f8c33a898313320ba41cb871712fe1cfc387c6051e2d19d600e80510cea3cbc41881330ad2424233ac0510ae215dc0848f5902664522251c2710f1a224c16d895b06be0d541d583a905d2096c30281090e8909c600982db06aa3b74138898101ca0fc492789df13ce1e9c4f143f194a2251c500878f140909c6449895b0016006c37d870f05da1b8c052401391260b6c4ad8355003a19d441887e9143e0bb4138831307e2004c3c58edc80270fc41aa801d05b619d4418827107ae0f4c3f2818900250fc64ad889306aa007416d867510621fa450f82e904e20f3c1d5825b07a60fc43448677094624521f8c35512b6224c00e82db0cea20c43f48a1f05da0fc24a3c79b0f4e2952138c95b11260d5400e82db0cea20c43f48a1f05da09c41f8478b8e1e27e44fe8a4d0f56290a138c95b11260d5400e82db0cea20c43f48a1f05d209c41d5825b00a2014c0b180c9062a0a1405f82ed089210dc21f868f0c5a1e2c32f85810b62172c4a3478b9126007416d867510621fa4028805302c603244a5801b0016027c18c92130f15252e4ad889306aa007416d867510621fa450f82e904e20eac12d805100a6058c0648315050a02fc18c82ed0026) (ReplayFast.packedGroup 6 0x10d431b53db8e3e14ec90c53d989ee03d29ebc53b24321afc8da4723804e1c0c0f2831a8e431c84391844a87830f043bc53d58012005c0e842838506051c50053d384ce08a29e8c44d0aea11ba9e7c71d25314f3636b85090e814f2e38b87788f771eec1ea865505154f263ca83ed87720fb29e3c6ad0d6214ec2548311003919463288788a78b0edc1f6435586aa1e129e1c6ab0d72127a9e0c5f90c654efe38f801ca77b1a2c22784689323136c4c853bb89d6118422553b9849a015a8dec77d237920d64318834a76f00bc03453b58bd21ccc319530789024c1a9d9c85b1172185a1f7c43d07de15141eb8784a76320dc4285361a6c24a429d5c1f72756166a908c68124214ebe2228630a75b13c428d53ab914a20d29d4c4450a354e9e01d840ea74b1c1492483eaa747045402a52cb88c24b2a9d0c10909c214329cfc42d273b20fc285539b82824a429ccc0070ff54e5e231814900d14d6e96084db26b54e564138136941708dc50541b1833606c245dc8bb0c294e4e8e18056a723200c422537784ca200c41c91f300064dda9c7c80300c94e3619980daa71713dc0b053898bf2198245fc153117d4dee377937aa70f030c0515385848617ac9c19276a6df17b44c6881d10824dba0aac15500d14dbe9b780eaa707128c42e53818b2e10929bfc4e11fb14df641f8fd8a67f1fd499f537b838a0bca9bcc26f00c94dde2f68235044d4dd613293738bda089a9b8c0f7263e03ca9b7c005044d47ce22c91f2a6db1cd42b18512a6d70c8c3825369911e22629b3c51f0a361ba439086c8a6cb01d499d53638e560f461e88784a6c30f3c07b535f91521cfa9aec12302f94d6e41f842ca6b3202c451454d8a9a011a7ecc4891fb149de2cb91dca26f00d493b88eb01a644da9abc0bf095947762f591dc93ab08244ea53558ff219329a9c8010c994d4622a885aa69b4d34326527780d249dc905534f86660bd2409c813114527d621189f4a69b1fec994c80f26510a06140828306354d2e24a9306a69312d40be534782aa055c18d527787a649da23ec47d12f14b562ab92d4a68b01f407b5343889603dc3968356a68313ac28c533f91d21cfa0ddc1bb004d4cf6180815ca67704a427380eaa67317cc113533788ca01a299ac03b007a0c6a928c15124a14cce0699252a663005c0e7532f90aa20cc0fd4a51891629428e2d1c500c94cb626184cb02f94cae097855b100f4c940be882d100d4ca62478a50a64b115c992532780ea0242992c12f00c14c8e03091cb00a94c86228875d092e148298fc3cf11554c7619980dea63715542855319a4fe4a8a408c8110ff94c5e1208056a4db1b949365315826649f2967c02b259d4c4e19b8220a623115c0998064a61f014c03e809d261b06dc013530b813a1bc404f53098292118c47a45778aee147a943c465250d4c1e2fe85fb0d914c1604e809f26071bc41795301839207342d482f4a5ff08dc955c5f303364aaa97ec88b114d49b619a8934814f49b417a40a1814e003405052fb89f21b22908d21104fe01ac0a381430a92081c20682c4a44f1d743a69235244e1b2297cc13d25214bde1e688aaa5eb124c04852f38ff2016a978c8eb00894bbe22887570c5923963ff87f70fde200c47252ed8006018a975c19b00b6474c8f452e9a3920132973c7f700b549a62d19268a5cb10a41134859916a2162971d1d3044d4b86034803b06354b7e23a84a8a5bb17e433d8630a5b71a342d852d98b1e18c28eac02b006a475296bc4e101dd4b5626d850ca39303548e452c189b64b02969c88925a3200402a52cf842a0112966c597033618644c48226a5971df42a252c980ea041407552c7817202f401352c58e6a19bc30d46078c0e1442961c19b044d4b062a9850ca57f1cd43378616a57b17b444552b5a56a089a95dd25300894ae630a88bd25454ade139819b0b2e089c4c48614a56b21044c6458d83421632959c21b019e0132958c6bf12f14abe2448424a55b086c16252ab84e6089a954c03525094a9e26d898c91ff21ac47f52a58236016a951c49308494a8606688eaa53f122c286529d91d60132945c02d25154a6e270885aa52f00ac1068044a52301f4079527387f649ca418c0cf10614a1e13f920aa4df139c93e526b89ce216a2dec24900ad167e06480d1063516362cf85bd0b19484613f84651401150e2a18740a3cf01f404f51b18b7e07ba7aac805167b1fe402b49f98bda099411449e18a96266639583d106ad252e099928700020182480c5eb04de192247bc22f058d23b62f6885a91d7081410b831a91cf123c21248e580c6000c11348b3916622a43a0406d88ca01b22b8c4610ae1237e2308f5491af11844f048d588c227e240ac1031029234e37892109187134c59e48af8dee46c22ddc6f70b7516e637b85b8869b0b341a647058de61c123bdc6f50ef51de637a877885bf0b2c16f48ab85aa266243ec46323cd21ce230894a90d721f4435482190fa208242bc8df10ad21c64398870908321cc420481d90e62072409c8731025202e439880a9117239c445481f9156207a454c8ed11d5229647688ae90c723b443144e991ee13a2411c8f71045225e454890090df22a4437400791ae001a44ac8d71129216e472885a8fd723943f5489191ca230a447c8e511491aa646a86a8911b234c35444e9912e))) (q (q (ReplayFast.packedGroup 6 0x90c93b551589e21482950c34f027e03c294ed29d008e4a84024529d807200dc8e4929ca813155c26d9408901b0004415880d0121544e227869108d954460679296aa1f123c9c0550d889a47b2a02d28f280a51ca904c26f2411542e49a95098d5e1b84a83c5c70bc154161a089349103220446251fd889e47f2a81c4892581540604b8026a9ff1fd44748740a9fb112c4cbc41f132d291e22e8a46a9f719e4318536581f64d92993c0fb264d1c2e371870aa39b1a1c8e654678a7e00729cdc4f727354b9613292e528cd53e622d846ea9ef159c23454f58d2e11c2a79c475094d53c60c48046a9df136c9a854ed806a4a1a403c12f100d53ae0c39432a9ab0e6c97b4663877e1c741a488ff0ef11976331843d0cb948eea6a923b26d553a603e80f08cb31e2413883cb0755195e32b86590895539e38d8740a9cb1b5438d860b0e7d426684c900ca9c71bc404d934e924f111c21f8927030e152aa70c6cf29bf0cac3824987889210fc0288987051153760848f94a74b0c9436987b12749536e3668704a9b3075c0fb54d78db20b8290ac5db2429535636982dea9a70cbca68c6eb05e5533e3e8833b123d5336850823f20fd421e11b9086a99708fc83654c9841a0732a63d295279553160c682c6a9871c6c94c54c187aa1e223bdc7170ef552fe1d483cd06b94aae1e68660845320e48e38229044a10ac00280eea38b11648e292aaa97b1a2449a482f80ae20bc0d954bb87aa4efaa5cc315051d52de38e877aa96b0cc437781c105ed1c46372871080c301840754033806200cc42b54b3866a0bd2388c3350e2152c619a86e505e552be02d838f10db21b43fe54ad8d0e4f42030c42700c152ae13182c4a9531d5c12e54a78d7a16aaa52c2390be609cc96654a38aea146aa50c7630c65527e11f805aa93b17b433a549b883e50c2495c92d1256009a4a0c33b0f8a25022a6c3d3008e01249ff854d01a6077c18d5499886611aaa4bc49b15e55256907921500994e4603293910555524e08a8058a9230aa419282aaa91f066c8f4548d8ec21b22a43c4eb08b6521aa45c13d01e228041a78286a91350fc07754878ace152aa42c19b0455491622d9244a907110c332548182a201f49a1547187c251c29e9c5f327a551fe3ea819685e30ccc178547d818a05f2a3dc6bf0d5a127aa3cc443004d51de03e929109f21dbc81cd30b0932027a465c0092071210642088caa8eb08dc97f91d3254951ce01a8472a8e31ce41c6546f827e063aa36c081027603caa35c2e9039151a6100819f0391519e1328062a8cb083416354638b52168436453af88664ebaa30c73b0bd619d2a2fc33301360372a2ec1d928b54a2e01682e9039e008416b819f2515516e2be85baa8b31a2c227846ca8af113c3b185750c6a147c2d485a124694f8e119805685d707340e581a105d61b2240dc5ed047a0d14216885d10361fbc077800527c5515622884450c3a1482a1cc3e72871514e91a8518a8a3227c285544f8b2e016c3fd8883255d51362d2862ea8970454a24c50f25a34b444515447849a511681e9380a887020c2405441889e15b43478468a87f490402a4c8ba80e0162642cc850992130c6454c85990a133c643543d8d2e179aa1dc1071295311e62384cd185d50e62b28184a86f0d5c07b543581fa0152a19c339082d50c605b8978a85f0c4418080de914b229446d533180124cc2a16c021039d50ae9988044a8531acc3558549251d509e125805aa84b29bc2118a74960b2bcc2118b04a2eb145c3748764a1b714fc79fc3d70f11304e79f85971f090cb6379832d0156215a25dc4a909750e060cf8441088e00ac01c802686f70dec1c0836f18d90dde1bb836516d20d845b6436586ee0d941b58c12982f093c60b4c11982244b4127910e982308fc11d917486ef2dac6088377183130ae11d824521fa441a60fd41d21fa436a1b6c36706da305e11d824b21a10db6127836786ce30ac60b8361183d0d9e1b38c1906da304a1b3c36706f2304287ec23f21f9508e0598162a837026ca0d54219ed604cc82540b5816a02c4013541f8eb61472a0ec24921b5252e8e3880308ae252a33bc677278149fe93f805aa5e74c449798804a8371bc417b50dba83644e412590daa837091412090dea8332ad45a5cab309722ae25a4c71727961d0445488f8968b2d2ca0c8b45099e2d22a0cc4d509a232f25a5c4b7097a12fc5a5536b8da64daaa0bc86111d1505637f86fd0cb5504e0838058967f00b404e48c380f6027225dcb3f1186504c25d84b51949504e64d84c71979230e26688c309823252009c45d00255046245940890931df4424540f82a64a3aa06c2490cd6185a9bed37d0ff9502e2688090a813046c9f09407a4061432291c4890a15147628e84330a4550161e98286967b0aac59e8846a80703f41248058a803042453953ff817a02cc02351e1808e01240ef91e0a7fb20b40be53fb88be11aa9fcc7750a6919d633a805aa593138496453f789164b02438c8711145207640e88a2a7eb03442068196a7e7033c01483fb080e1034982925300f64bc29f8c151226f053489b53ef827a01a29f6c13d251d4fae06993e985ca02729f3c23304494f963ff8056a7c717b411553e1823601529efc10900a9181e3038424a7bb07240e685d511a118de3c4878306021ab449a462f8c5e) (ReplayFast.packedGroup 6 0x54bc02b42f982ca039c17d82d10d460be434f82cd05961814709824500ae1ffc3fb886f238e23d46c0810701d203bc1c7838709ce0f8409c873d1152209247ace13048a015c3ff886f059a0b2c09e92f71ac204641c7873328d223d468152f7827a0b3c1688e13048a015c3fb87eb005e4be421d8433088a53a403792f70c6946e696b951b1a91024e24780929acf08b46aa813d1ace3774a8d8d529acf0b4416682cf04664f8caa387ff0fee17cc3f787eb1ace08940178263237135566aa951b1bf555266b992d71bf5551e16682cf0466474c9f155458866550e2228634aa7b08cc53354af859a0b2ca57553b9ae64be46aa54af848a047ca5755378c5e1ccc11682cd059e0b2c22887570c6217a4a9780570ffe1fbc437822b1ba6375ca9e8deeaa5f54bc12282331bad54be6f8823b1ba552060289481121554a67098dfb1b5621b6122951710da015aa92c4890a25546607385e91a4608eca8c9538845b08b407393eb19c553ae23181491401536e00880250391534e16882cd01fa50fc07454b780fa03e2a34c42f087a18d2a30c05106364b8401d807b0872009aa20c6ef05e54b862a492e0a83704540868d609acf393ca8d8d66a8271c0405f831a87170f8c1c553a58226045470952f19ada4b5c6d55275822a03f46c0522d88a21d8c4b84d3788aa49d2670c45f28b108b634880e727d608b46708d21245a34da670c0e727d633549d28d2905a20b24167824b2a3a338402b858f020e046408987f7275e346c68c8d1f0fd600bc97853e78eea2af29d2c691045a1d8c2288633087a544a116c0e71a564f9c9d2845f04594f9e9d280e727cd4fc66e685a51c8d4e9622793a50d22546c96b80e705924fac66a8d191a3601f40148e272a2610ec21e929101ee18cc1a7839924a6027497880cb08b605829f5c45f2a254e9634893a51c8d4f3e05980daa74b086c9d293cf2899338602a87ff10de0b34165824b2a3a0e3c66cc58f0e6618ba116d51b25ae0b34167803519c23364034920b0be6098c11687ef0ffe015c9d1823b1b4604f46bb53e79c2634bca768e4f1bba54dc11d9518a26f0ba40e54cd9806a01a490583d3059235c466c91371aa54f3e16682cb058e0e541cf8ad099c300d403494ed059233846b393f11b1d4e9616682cb1b9a377411b8aab058e0e445565315849e5182987c02d261d4b3611c92cc80db01440364659a4b219621bdc2a527490d961bd8364a5d7139c98a523b84664baa480c66b120148b6129952ea38b0c8c91d50fd8f46536a863c24f282530ae1af8c2a9ebb092487e4e2780524faa6fac24f218d371e34c821293f308d44fc458b8b1654a2679c3c929d533be015946899bf0efca5b48ad88b6510241ec3bf279d0a0e232828290770e7ca69482f8f9e05e2404c33328351a9e05b8a1e8b1b17fc2c642db8e020b6a352c6e1245913a621e863281cf389c35280e704aa13a2073c0e70d4a13a667b93e719e5039e3528e2719be0b3416786a71012163c2278e470ec6471407393c10bd2111471b84e92a4a33ca404c6a519be340c3538e270ec6039c31746a78d4a1a9c2c785a519e620bc67746a78d1a1a947138cdf0c5e1d8c68146a58d4a371c35393e71c051a9e6e38de28d4b371c71382cd059e09546fa84510ec647142f484450bf238dc073862f0b1e13a4a928de289d320f44418f5d0849039e8e285f91c6e116422285e91c4e1d8c228860519be1a9c351869f0d4a0b3416786671bc609cc116883d0fde20ec44187ff10122174462805700aa0194324823701ce14b429084e9090622b42cd8424a38b389c3b1845104aa1a443194df5a38a371e6e38df49bb317cc1154dc79c4e0954346953b0ec654bc317858f1bb2371c417c2cf059608dc417554196422bbc3d38b22a9431144a50553f880e0b1a713ce271be9474601591d09beb37d49f38dd8814f029c0e548f1906e23c2a9ec3e10711389e7138e2aaa6f17cca9c51d3a3a608aa8e2ccdf1c8d389e67d868d2a6e08bc129953b2a2611c48e7845b0aea38dc6e38dd91c4e3694139812f238954ee66f8e1eaa5f086c346802b0b4a07343178757002e54bc025551d8496547402b5539859a0b3c11d822aaa6f113c346821b009a516416182c708e2531421e83c728661f5c3195535816605828fec45b0ade47f2920d24101d154ce07e81071b4554c6278851eaa5f05e42f3409385a20b2c0498054a7cf4f9c8e993e2aa5b0f9c155552b8ec65452a93c66b0c8d548698b82412a3b1ffc8fc951c9c230854026453189b614c266fccfb2a4e38446d292d72a364a140178cdf023e4e62708c115273200bc9d187ff0fde33eca9380291c56548470855298e5a180a9bed37d2745549ea8d8d5caa4b09cc1165523846e4ad2957c55527f138468f18df49afb163c9574cdf8592337c6ae8d7d1c223694942802900fa4a849f59252aa2f0914a8b5521a7ce376296bc10927be490496b546f80524a14067929d24e651ba8f3c029019e479a96bc2d1059a4b5a9ccc2d1059e4e6402a54c980565322a62c04f0d2e086ca6284708ad713ac2b5851aa5e301f407b9291079e00a4067946d25e1546e16882cb27c2124ca8d546b805a51aaa8fd31927c1547616782cb03654f9e16682cf04ca4f9aa8dc11b0127024c3fd55198fde4f92a8bc2cd0596044c1ef8386a4ef)) (q (ReplayFast.packedGroup 6 0x2aae555811f02363e9a555d09d02323eaa535d0a3023e42da503c475093123d627084db1d3521b6244848f1ac520962478fc08fd709543b1862e8e7b42cc08d8fac8d47066c99c469f822a4b52274c42f09d116a6764823b1dc9168683b823721090e3e26d85f326a10e26346944c85f7139c09480ec85f300d4167c02923c50b2616982d5075908b616c82d501ed089605c80b3167d039e8398109200d001e00380e71a55001e003822f05a20b3416780570ffe1fdc3f787eb005e08b4112826308e508b66708de283671a2c31640078366001c07382f91a5e15d4227822d1a4e0bec694824519aa0b24a8c80570ffe1fec4378883071218d42c79521084a348424185a90b42514a1c4c2cd05961ccc3ab838907c2350217dc1b3045a039c0038d2719aa0b2416782cb05f234bc22887630aea147c28e84450906515c31a8d210b1e09048fd842485f3039c00381b3045a349c16882cf2a36346417c80570fee1fac017928519c506ce11680e7000e349c68f886d1a5206cc69784510ec60bec68d94d3025234cc1c5c567070f13ac28f42fb81ce001c68f822d1a4e21b469481b31a5e1d8c5b492f68367039c003822d1a4e06cc68f42f98466348a0d9c2cb2a3604549d18d190ffe21bca8b8d2914ce29ac12082e91a41051e09e876f002a01a2049cb4f16e214bc5be40078366117c00393d10cf21a3c116838701260b4416682fb272e01a4091813d028e1e2417c838b048a041c9208056871708b470b952f1c3a4f9c8b442f99aee364c6c78d85048a4f9a003c3870366117c116838b05f2163ca908d8b0b1e548416882c9059e04f40348015005e001c3fd805701e603c412284f90e5e3374a318dc485f308b422f81b3070e0e2c22782fb00d204f4351863505f21ccc96b94af1aed0bee1c382d1059e00bc00387fb05f50e2e6f88dfb2a92047c09e93b727310e1e0d9845f13c606cc22f822d070e0e2c2c795211b1606cc22f822d027a359c034807d007a473ca45438b845a117c0d98387089e014416882cd07160e3c34f86a30c6a1d3c39e844b09b220948dc8d81291236040818d60904b0b3416582e927aa2b443acc35d079a482a39ec2cd059624641cc891c8d4717a4727469f9b9a4b5c6b7438f8366117c116813d1ace4a44034807d275e00f433c948a87170b34165824125ee2aac1cc8aac870f0b2466d95491aaa04f403e80692542002400b803d28c2167c201818e8367113c16482cd059606cc34f838b0d46163ca90875900aa1ffc3fd886f11061cf421285a90b42120c41282452a2e0e1c1c78cd707c21ccc91a8dbb0ae61462412c58f2a4223d23acc58f2a421d646cb85a51b611d662c79521022623d2351c38b0d3e06cc227845f00a20b3416595370d1e1a8c02a87ff10de1d641229517070e0f846dd475980aa1fdc8e382d105920b3466e87590c6a1d343ae89970896136427880ef1aed1a8e11681b30d3e54dc34784190716113c22f95330d4635b46d18dbb09e2091408c83e1136a52046a646a3836654cc116869f2a6e1a3c20c86790716113c22f8051022604346bb8d590eb245a470e84f1117e18d41f3844b1c2e49643ba8a06871706cc1168df11b3e044c1c580548d3f06cc11695290d3e1a8c02a87fb110635f402a87ff10de0b344128da3048a52bca3887331b761a3c317482580aa1ff441f87ff10de113ca8b87590c6218d4347873322d2158ca9247598bd2551c6eb473d9b8a545c6cb46a3823e4e946d1469f845a06cca948df11b3e047c9d1838b8ffe1fbc437869f0e7a113c16682cb0c6218d434787330716383a34fc5e90d3d06ce227822d0eb2163c3518763036654845b48cf700aa1fdc3fd91c711061094412848305a20b3407784d90a4133de5b48cf72a8e17a42f994a10cf2363c07e8db899ef35c407e8d9a96d3163ca908763089e54542418425111220049f18dbf0b4a378a0d9c7630b1e113c0d98dc30b4a380a0d9cd9f036635cca698123251e33da0d9c2cf059654542418425110e374c8fc823703651a8e3ac858f045a2da4a908d8b0eb2163c1168b692a421a8c3fd8883084a120c6a493f12a36369497c953d1aa536963ac858f2a4254f46df4d498eb2163c1168b692a421a8c3fd8883084a120ca0d8da51b552da66cf8dfb2a92355408a93a30ffa22fc41f95031c011d6670587590ec64bda3acce0b0596391c3ac92f124ea53ec96b951b1ade35241748e1304662da23acce0b0d461ffc3fe87ef107e3774a8d8da525ee1d6439992fb046637bc6a98991117e377a6d2c1151b4953ee93a80550fee471c16882cd1b0203bc2158e4faa8e384a6eec44f059e3774119954723d217a4a7d8e4ea8370454a0d8dcd25f301f401682e90149391e705824125ee391c97c811525f70b341658b6907322daa97ccce11b61391e6708e46a5ef113c31786350d1617a4aa38de29c1708b46cf8e0b0ec618bc3458e029c17113c1168dfb2a9235549d18115117e1fdc3fe8e01107e136c2ab850f0e6618bc31a86790bd24d447054e1989f64bea709cd7125ae37726c5c82525ae4fc247acdc50b4a3862412cd6f0b4a362a39ec58f1be2380ca8e85a51b851a8e9f18ddd2746366a17dc22d05f5024e16882cd1be2024c6b9810700aa1ffc3fb87ef238e03bc215869faa72374a049c0e309e254ec08c809285f7) (ReplayFast.packedGroup 6 0x492c30381b081c31a5c238856f0aea50fc9a0860501c248747748eeb0e6a3acc2cb8ee30bda3b0a771c4db0c3222e442d873788ae39b2070c69708e215bc2ba8551287e18140708ef50e6e181e39a91f91dc63c0c773848908ae136c08f939f0c0e016a771c66925e2184c7714ef581c21a5c238856f0aea4ebca1f93410c0a06c439bc25f298906c677d85eb0c0a1dac77d8ef51dc219a43ba873727324d446688e871d32436c94840e18d2e11c42ba855101c210ac2f585ed2246434c39a848928a24e02070c4070d2e11c42b78551287e3d2c07081b10e6a3d0495992ad04c64b34a0d90f71f6e19a484e4f418e6a506c75b94a51e0506c6070869708e215bc2ba943f26823d047a8804f25664ab406680d50936098c90f8f7321e63fcc0d888872a1d3dce33487751a6e32d4462842311753d4677d8eb50cd24ada7a0d0ed1dea06c495988872a1e3fb2070c69708e215bc2ba934123f2013c95992ad019a0354070849b04c6487c7a88735259a3d043098f3c9ea33de47b986690eea32d27a5c4070d2e11c42b785750aa250fc9a08f4b1ea21cd488f92b32572506e22b84db09124e7a95cd12b219a3f0c33485972571447e766941b1d8d3d46762911f2246013c95992ad0eea19a406680d50936209490f8cb49e973d447a586131e91496e1d5925b074947e673b8e710c2639ba0d8c7ef23f2165c0d8461388aa184aa29c7351b7d49fe93f950ea89b16cc2f1543f849e08fc126822f0c0a50fca26868721ca3044764820d25ed5136a2694c51d8151363408407298a0b1c1078eaca87f093c11f943f221e093c9a09169045e1a5ca6284710aea15bc7738e6b1dc2506c771543f880e50fc11f9116a19f08fc12690cea87f093411793410d2e531423882c70aea15bc1078eb51d6e399c75d8ebd2837115c309442d885a4fc641f85108c271cd42f5855509b653bc9cf88b90846184a94bcd111a1a0c6a939d273252d184e2f586690c254f9e2ba844d0a3d4f5637e865ca76f1174a5653b38e6a2c729d7c43b086611b290ec45d0d2e086c238804d239a033406a818d086a4ab4a0a921d0d6624d497453a589124602925c697041e479401591d108e2279c0268039031a0b141478313249e49b49258934a5ab12247f041b184724b540d8539d910a10ac9ce53998e6e046433a53878e6e1e2a6dfc6691b7d4dce08c805aa6cf094489b53518e6e041c33a52f7880e4bda9a4c8cd1119487692b921ca6831a6498a533b8bd61164280c88710fe2224251885b10021864280805aa673116413988e591ca015a98ac57908e14bb602b87ff0fee1fbc40192ed26e54bee0678196a5ef094416352f1823e4c52974c5e70bca16042d952d7868a041c11492e6a5ab07c4a55405f84c6048c02f52c383d21c8a93bc439086211ba93ac11b09264ae430392a4802711342b98012a4d70454845524181fa35360948d4ca47f122477e460788561ff441f87fb1106181a845c735211536ee80381291b75481e2448faaa3f71bd437b8642a3b73a3c2498efaa37300a42a64d2b85d234aa2a6c03528e6153494749f3889a15cc4f951b3889a159c9a0516b895e4d22868c03523a1428608380fd2141427608d90858e6a19d283bc0fd287e401a808c3e70309068621081a1004d17c6337952c89cb17c4272885aa01b13c407c500781fa4cea7d3c8dd0ef13e4690385bc9d370cbc18d4e4f848208cc8684e4788aa49aa70bc07f0931207670b881d25911e1e3c3861a9c3b01a400a809d065e063a70bc4e1092604142864e1392f2153a252c4a50a9d383e2f98eca9c171c0437e83f09c0727549744e0189ce222c4624dfb8f7e0a2a6f8c25b075d37bea7182f50dd614726f1c1df044137361e38414913717aca77481b8e76226a40bc475236a027207fc0ff1b9a205c40d47b78cde1cdc3db4ddf891e4c9a6eec7df083134ce0628d329baf0f2c3c4472d8e5a0d6a6e9c0ff1b9b0d1417d4dc583e2073a6e1c343071936fe2f586169b7705f403893869b731db43f04db18fde08e26d5cd63110d36962cb8d6285cf034c1734da3907e4dfa6cfc2671591366e2cb90769b2f0de48e240818102009a6c9d23f0e09363e16982d7039d362e16982d70d661b142d581ce9b0b00a4065807b013d3606187815c9afb0844100831a9aef02cc18d42e785ce2cfa1e7c3cf075135ce065807b0181206e0948d66847317b411c92c282171384085881a9adf0f341434d198be63462697c02b042234ba6b6c0210391359e07f89fc9ac7090c25185ed1ab23582123c2472365358611a91da9ab31fbc8fc81b105364b0a080c4e10201226e0c2889b0a2535562f5866b27650406080850c9aa71cec9cf4989848617b44c44d4d87ce15740c04d49841216fc2f241d38406074a4c4c9891a3d34ce08781849a5f0b9c0e446a384ce08d4351498993124b0a3f6c8630fd934a60888d289a5701f459f4d2989264b52693c4f101e91a8e351898924ed348e27b94b69a430ba406d4d1f8b2e090c30a4d1ba6ce112a68cc2670c8d33de089818099c713c49a24cdd8ac6336e1f18180902b205466d810d0236404266dc8151f223e6a0ddc1c70375335e17381ca96e304245b88cd5a406016a0aac03b02a92dc627081090a1d2da621984450c652d3e228862f28aa18d2568c113021a40348b588bf1fb5)))) (q (q (q (ReplayFast.packedGroup 6 0x94c6c553f982364a949f9d3f30ff94a6e2f9819b2a45310e45c8614982b4a6c44c4bef982a2fbc0d68c42816f02dc2564dd9833637629f9c83f27ed05562318154a76f00ac7a8527f8d6e0692903c88308494756319862f0bf616c2873c103207d039e08a80e6928f251ca3d927aa19f04f40c74f979f2e041c08f8f9a95a31dd458547459bce08dc6e8461b891e481a17cc11515a109ee059815c84ef1d8ca984217806a01448ea861b28e64a3c22f951304ee09ec17c90cf0052012402393ff042e0adc15782b51bea11b42388431089a1d148dc86ab0d6e0694013807d012e05741ae856d074a1da41b68e1aa19f186c17c845f2a26475486790a921ca462c7f2810d24fd433e86790e685f351cc13b845f2a264a3c8ea94ed05f2086c34b804d272602cc869924ea73b1d6ca9853998ea252329c9c6fb0dfe1aac35b944ca447439c126823f219137d635a9222928f10ec217927b128e147a60bcdf5182d428619c80da8c3700d4942930901c24754947845f2a264fb430d812313c6439c8d38ffd20c6467426d927c8457125403f809e81db114428d40e981d203b4002842b0455410e2b28180a02b4284821811320294d469c580f6a1bf123c9a84c17982e437a9a8c4891fe1082e18180dc83ff082c0ff831aa69304fc1a78d26a67713842885339862a0c0c06d5333889e1a34316882f28794b7639181e9063510a618184288bef17dc9a446318d1a18bc31892dd058e0b0c2fd94cf236e177a98fc179299e065a214c301051d03be213842901de0014115531984361a3412a953ea5cf15d42384cd5823e335495c52cd880e065a95cc739132132fe2ac8775197d4ade2228520a4e7033c93993f2a53b0f14162527588e23eec226857323da542c927524b8be64ce291fc7390a254066a0a9018a42f159c90b521f80fa027286fd0df046e444290ed0b502124052908c399014947e6890823721e1439e88c823721cd421e06592baa0f3421c83c512f846e44b288fc76308a218d287dc6b9093104ce22c84e702664fe287bc763169d43be014804926660132869c34101b5103e7a882c3058e0f1c2079432a19b49b449a86e1039d406618d8279058a3d061e5866084f309e47a04ffb8ada11c27e4c3f524a53eee37f86fb0bc93dce18c830701b53d4616982d703913d2e20486129e8309f418d4e87822a04347434f11822604547704ef58bda3b3275ec91f126a1b8c2904e9b9216338c98f95149c0304540868fb49b7f1134a7b4db985a63a6a6cac45b29ed3636128946a8c0f030c69541b18ee2425c3cd87a1160d03860d8860701c2186c9a081b11de535e635586b50dfa36e2448c6ab0d6e1bec2d985dc8d2b0e3c08f92e68c27083c34a82c6836303840d8861329da3bb2309c0e108be278c0d88d7928e64754131861321f644bc8cf85ed0e6a4b32309c0e11af24fb422f91d5261251cc1318613006a06c494289e311221cd48bd4d7983623bb2309c24d047e184c86690190bd619a46bc48918cd217ac6df86751172224469b8ff70206416a6bcc4551c0234da6a9c58f26cd184e126823f21a506c63c680e11aa61a5c30d81b108e215bc77586131de106c634b845f0361354e070845f0d2e186c9e88ee8836306c421a91ec836309fca758283282a06c4330461b8d2e4a3c0278619831211c20d8d2110d820072070c1b101c2181e9a0918e83630384a1f93410c0a1a5c23893af0aa215d40d8845d239a10d4a0a91811de6531490e820d251a013c128802b24ae00540c49169253a03cc39d8b711b2906c634b84710ade15d42a880e1268206c4303820f24964bdc7888e79247e3c148b485eb08b2136c6a94607a68250fc070869708e215bc0d885750c0e013c959821b01aa126c30c861b0e6e3eec78f848927024cec8024737a6324a9230dc58f0b2e108c30585e71f76247c08d8ba88c33186493a8ffb200a17ac30a8fc9071e22e230cc59708463eec08d8ba48c0f3c4491f8f051d7a17ac9c094ef10fd06c634b84710aea03849a0918081c350fc07081b108ba1a1c9db91cd08e24ebc21a85510ade5054303917b0e6a2dc430c820d251a013492b8015007206248e480f31b1918662448ec91dfe39cc2f684db08ae4e7a303c1b10d0e11c42a880e1287e3b8c303873521ca12249c99381273a1862303c0e103624edc8bd41b181c2181ca1f80e10362186c8bd8737041a0134067918d1fca17ac84e47378e6a3c2477a85eb213a19d40848e8b27363a7230dc5750c36199c238461ba87e15d4776802b041a4a344f3804d019e186c2c7918d1fca17ac2478615117a109230dc017039e232c1288dee836303840d886078cd246320d8c0e10c0e11c4a1f85750e6e1cd46bc85eb03624e4c30d4737a1de467c2cb85eb0cd2352a303c0e1287e199c39b86069deb3c243098efe8e6f1cdc6bc4ee38b2e43926bcc7350f15181e333943f01c2181c8778597233e17ac6a5d3930c29181e30389e28e6f17ac8c6460788764f9c39993930c3636fc0d8c59721f50386a1f93410c0a1a5c23893af0aa215d42b780e1041e4bdc3b581b108ba473492b8435282a181c39a8b710e6e00ac959929d093621b41168d4b175204646bc47379dd63b0c26d85ed1dc6108c39b939e8c0f3ba40158e21253906c634b84710aea4d04070820f25ee15bc2a893af287e) (ReplayFast.packedGroup 6 0x196c1444c89991e3222646cfeb230245a48c48c9127f131d622680cf250a31d40264c89991a324c25e8c8898eb005401480cf013a027c1988c749923093c122915c990b06340264c7585a6033c5c79253078e0f4c0c74c738926046ca0392a4964b4a3c01a94f091ab126c62784c918610e961d283af0e4a0d7231bc3cd24b60eac1d282150dd648cc93145af819e063a1f0d26d01390db60c98470856f092487f4193832616bc15b81df06da1a0c143436d9922033c2d782b7086e10c459281df2392113424d86fb0e0212dc63986b90d56033406a8df500820db4227876511aa0f8431b828527da4a3c042835d030e06fc1d543e186be0f846e68c8498e7123c6ab48d5891e35aa31bc48f1ab516be2d7836d0056113464880cf093603342198049006a18dc1448683292a31cc1e988d517b312b45ec4c73807251f25fcc24925d518de1b6802b001e16bc227844d1922033c24d82b30c6e53240e486ef0b561b0ca188bd9896e130c25884c9197916be1b6869721a219fc144436d992203542278433085e54b41b685af0d2619fc5fc893517b246dca264bd98d861af45ec4bf98d621ab45ecd431131215122d7c36d19220334067844f089a107424d85af104b12248bd45af904a25e435885af17b23b8c8c54bd99952133c65049898caa0f543c24825886610bc2a284b70f82483a31bc6972682483a1b6c44f06da18dc3e6c0e1231518de64880cf0cce113c22682630c6e123c86f84891f9e3ed44c488248c6f113c1b68c91019a12b422680cf093612dc90787110f9a1f6c5ec863697ef0c7c6bd4bd9889e37c231bc261183e18dc617436d99220334256844d019e126c34b867f002e12dc1b693ed051112de65284b7099e326a5ebc00d002a012231bc4b718590db6349867f0c6e32440bc926d0baa54b434b80cd095a1134067849b06da005c86e8bd717b232846538bf918ea32540d6852f21c52f6625b8c9717ee327c6398c9d0a5606b43c990f897af2f6425b8bd6a1bb0f4ca114017891e4b52007c017001e01221b6c0d5126a1ab40bc926d089a033c24d844f085e4a3c01a94fb030e096c1ae83ad06da307c8b49537221a45bc86e91710d4644d2a9bc4890abe30baa99c24924dd54b664880d50082077c15b8de30cfe54b41468193878e0f4c0c9552f848209248784ca5992a12f4652552d885e5496a7d8286992301340ef82b7192254942ed867f051a4c249478143095a2d12a92cc912a4a54bc18284ad261254b4026552f8e0201346f1802b008e00dc92986c712f154b60ef8c91056e0a12a92c04d2a4a1a0c90a8b44aa4b324402682b7145d32461e383d303293236a928c91191954a6647954099235494a944c8f99223234a928c8e99231e5c3cf8791192154a63d58cd2aa4b1ec43cd9524991f1e5c3c78c8eaa4b1e9c6685055a7f241549758f74aa470f4ca094c59866e373262acc552a4630ec2648c58aa471e5c3cf8c2898ab309c629879518a9496e18083f7079a496a903d20700b54b4e9698424a8fb00d41424de3856e378a9b2c02928ed4ca62ad947c81f74d9407d8075265220629f9d3e102364fca9aad3551009548622f89e2aa3b1a7c4518801274552ae27d94aaa4234844a8a45778eae15da976c24904ca4bb2528c111000229429ddc80323e54526133823329da0f9c8a44d6f807a35bc50042478bd619ac1234fcb88b63f2a3f2c4090fc94ece33793b2a4d70924a4987ff0ffa128c41f92bf085649aa255c56709d6055402894730caa193c2a284ab2775546e33c846e8b13079c2c485c4a42301f49088ce2a86f1f6c2ea870ca1f70cec37087dd1269365e3d38d969af70b7c9d881f8977313a43304baf893601f41738053171e2e2c909802b24a62ebc04d80cb063635f40cf81cf004e1bb44cb4baf893601f4909930b1a56126423b9436971f1aac87d4b8b8d8e1acc24c4b89821235ea1bbcbbd17721e645d7436586ee0d945c78b8906c62e2a5c7c37506d22e3aa8cc02d05d20742a8bc78f15d9542e0d88b0a84170c541054b43847e492a439c4eb25962d0c43954fba4160f4c034473d8e7a04540868feea85700aca1554f78e3a0d2233bc4510eae19da808c56320212a8e22f846e95431b8c49a4a9d95462a8414e8a9ca9db08cca4954d387960f143984e05805238128ffc2d505b204f40784e0585a60b648ff4deb8d661b1c16982d9093202924efc46113bd379e119924a973b38141198de485830a3c1604851916a214259dc2331bcd26d64da826704de3492592c2d705b2010e0218041004d26d669f82651bd505be1ef892082d70f7c4da416782d605bc0b38b9c82d72cec0b58b249b8308fc6e04745849a1d12806c2d505b240329c5c309061a0b5416c80f1271608b2a5bc23b249552ce12993b7841a4eda164c7630591368e6d187fca95f13c411654ad813e0ccc052469584761a521c4c2510ec60e220e5c20f04a616941c481cb0bce1d74a594829905205f2a55c07d06a603daa1fc117287d5296399878aa91b4b7c290548b8ffa20fc2b08512a913480c28954818fee5182a3dc43b0a41518611f80568c63083c2d286309bdf0ccc6f75207a40e1fea9a9c7350ac6144c9a988a29e9709447a5427788a209daa2bc34301f15156094926e83ef0cac0fb411d823a50fe39d8512a137094484d541b9ea2)) (q (ReplayFast.packedGroup 6 0x1cf4a12544fa9c607fc19986771bde063406b8217041a2f5ca7b876f1603427ca1243fd87fa063423843fd86660ff406f4677841e179c2f281c52a59103e5858b010a5e2a3a1fec33305ea513c0ff8ce305e6538c1fe909f2a020ccc17a944f05e6538c1fe8677041a53f419982f3041a0bd404b80990b561adc0d082c303d2103a1fec3332a4608341fe85e52a5b523c1615523926a533c3ee851c87fb08347dd82d3038a43bc2f383fd126919de199944f0cee037a84fd09f2082044c809509f820e03f484f467786660bcc1298217041a0b0c94683c703d250cc33b828ea9fb232c946544fa9fa513aa8dc5a50bcd513e0ff943306660bd4179947d289e0c3c189809929c6103ca80c1c528490dde1bb95010f521e445da5501977e1ebc5d9544f8666513c17954fd86660bcca7e820d01bd53f6a7e8fbb1c6153f619982d307fa0bd4877931ca60f18cc5b49306a9ef0f24a4554f187e22d648b054a78a3a1f5491e8621294d53261fd942ea94b120439886c8a92b1bf41e58db8a91f0f1c37f81eb1b71522e9a88158a8fb0f241fd94e92131513e106931ca89b04647cb543785ea1ac40425351a6a203c25d5c1e7175507fe19983c503fe50dc1794bad8a12141c5064bab83da4d9227dc5090a0e2bca0ffc3c506ae13ec35686b506660bd4169841303fe43bc06f44fb830e51341e284fb252216d227dc43b088213ea5accb59175a2eac2978bb4975b14ac2948bac96b32d4c5a8852716b112be04b809929c64d944958925293612bc494544d86660f1417a94378d5a0d5aa14d42314e6140c537542394f62bf42828b08a81b09141279154a8132dcc5bd850316dd4ea60dd944084170ccc169831b11d6082c0f081dd26cb0264a80534f83c24d3a9afc71b077e4f2c33188f9046a4d7a7e5c71d10c24a547e5826707812b462ac8ad09297033c9b24829824e252c41449918e6a2642406c12f2656203499453a7a94a46ca27dc43309f54e0e22f93d0a64b3d549924331837a0cc29bcca71097229ca9b0ca79099229ba9a7c1dd004d4d0e2c280268d9f1b3c3824edd8ada3b72975c7270f0544d62cb9134a40301442329200a5bf10d49d444ad80d200ec25652d584e20f5c0ad8161238202e407b529d86763af2943d35f11b54a0e82e812f1e5149c634c846ca4cf16140d2453d8a7a4d5a27ec6c30d7a13f26cdcd9b217d2fae35686bd0b652f4e5f48bd30c7e2faa92dc6c30d5e12628dbc0b3222314fc0ae510d825e049c82d45d38ba6498a47ec639236d237646e936a919b233447e475d8b6a0f3494e44fb8b6a0d5c03e84fb1be11d361878301043d18763a6861d0eba53f2237c45b0ade05240aa8a0108de44348888978a493198432d81eb0b8948ce07e894b0fee50d28b9c12901fa48e4a1a516f8792105289cc6e9199d437622790dca26b093490344798926502223bc47908ee03da888c6bf09e626242a5510d8a8e0fc427a8988a1fb1c6c39f90f9a82e4a62198c33129a131b60ef952298970b4c198831a98830f240c5816087070e0c1b88c6c987b1b4c933936a97a30fac924936a979b2f3461e8bcf0a5e312a5e6cc41179a149c5e84c418a5214ac6204c6f86c60df41ba8c6ea1bf0c0c18a80de9fb704540868fda985730ac649457788a215da86ec45d2a351c3e124870e9203116448042318462523a82ac33b286d3f7603e93609f970efca7b4e4f889a3f2a6dfc45b1b7d35ce01b8d72940f1b8c5034637865643f223ec0bf0c6d02ee05d847c9be3014c9a142eb9b1e0baa6adc727089532f63fb8054995315846454bc7850a2f1a653c07d26c22eba652d23700a9328613288e4993f116c2364c9d88ae216a64dc06b05064b8264bc56d22c132563fb93a2909311844244c939eba4444119913899234a1c03593a6991f17ac9c191dc991b0f9c8b44c898bd65032643c43d0c5931d6244811529164e8a62cc6990af5315608a824d289d308622e89e2983f117433f93d0968311649bc48d58ae611c20a3c45f028d18de29e92de86db1a4c98a433f8e6a1cec8b44093889a113c1b6856f18ea024c3e680e1298a063e11783648127113463a849b06da119c2b78579089e10bc04993ed251e00d4a7d8143164a048c0c4802b009a077c0c7833f002e18dc46a91411bee37e44ea48d58f1219bc1b24637968213546584365a30a3f9c9fc917c867f41447f59147232654cc8c4418f867e50a449a4093886a10cc2188437085e024c1b2863724ca077c0c747898492393a0c7d271031d18de0ef80cd01aa06340c48041183e0a141e680f50f120854144865b0c6e498c0df86c301090d9624d8433009a2f5c0c6818901e60d9446a882f24da37c246acc2103d6179420e90e523160934771825b11a93086142878984b6496a1b2c04d01aa0334007802b219a012401c878906ca307e1ea8df500391e268288feb228e3dc48c98bf923110d9600b818d15fe2be43cb879f190d024e24d8c55009a003c5eb80d5031a062405b80f306ca024c01590cd1911024e1308c1f0f12123c2448f9701263fb23c4cc35187630843cf8c8c86cb035406683d50f1209c400e86ad1bea4d3c49a825d19de35241b28c1f22e641547ee4c5583be4a0c62c8c91006e0334023802b191e098460f876b18aa3232648c4ad18b2323c644c76b19123232647d4950ba6) (ReplayFast.packedGroup 6 0x3b605380670a060dc407694e314e613145374503831a0ffe3eb841886e303b453c434d97261abc5d84131976629ba033c0ed1606019a095c525016e2d62041c71b059a1bcc0eb832b29be2364430929510aa1dec9e5812b0262402c133834c80cf020c0768067292a029c0ff83710b1e0ffc5bf8b5b0a0606345a784190c5e1e343398b9916f62eec111860d220d19ce6158b7d16ee18fc00d860b119a19ca281d4e317522dfc2c7851d120e2d8c281903316ea2dac1a2910096eb08ec8804b6386662e645bd84c504462efc3729105185652f43174b5b83fe019c07680a7292a0dc41ff824501da299a1ffc58f29c644cc5ad83ff16f62dbc5be8b6b16ce2de438d878f22d23f2c47491bf29ca2e1a1ffd133192618bc5b1868907fd2d8e8b48a7b14fa1e3c53c4b5ba266163c19986e514ce09248b2862f0fb624d21b8c0ed00ce525405381ff06e244cc5e086e529622d8c0e09055172e2d9c5ad829b16ed2d8e5ca8b8316ea088c14b8293221e2edc2ed8b62978344cca71833314ea51040e08385172f09248b285a507ff08cc887438596f62dbc5be8b6b16ce2de45ad86d70f1e3f2c46c94de86e303b41c281ff29c62ea45cb818d07fe241c93684c506e12e5e0ff94e301da2ea40538419172e1f742618906972f538c0ff80ed175213241b8cb97177e0dc45bc4b87a05e2dca5bfcb7f170e0dc45b34bb3898a29e25c9c7a50f262f02581c33326f6538ca1249079726241c5d94083870a0f240ff8083088a03d2041c385079207fc041843301e9020e053808316062d3e0c68ddc960707fc1c283c901e253a49ec82db06660bd437280ed26f229e2041c1ff070a0f24078833329d20bd437786e5010649549ec80ed292a029c31680db031a0ffc1bb916904ba46d45ac940d14cd03b61c283c903fe0ccc076818d160653a406d4b0381da029c0c684190fae1f7c033949529c60ccc84c83fd0d62198458192ef26f6114431946b1885e51ea076c3850792019ca4a80a703fe538c07684190d6253a484c851d25be49ec3ab87d50cc22c0e12e901516062d3c083811320112d3e11e8107181a2d3c089900a981b044c80b4b03a26609245818b4f208a03f48514b4f8cd6099c6064b03a04a03f483f42ef85de025c04c82d326ca0684220844329365292358d38d01db0e141e4949503fe538c19980ed05ea49546f786b109f62c0c9ec91b5081e458408c8fec960737bc17944fb89f6508a4add13302323f3a493ce99020e3b823b4c11f226503b60ff80a7292a019c1c283c907fe03b493680cf29d2538c3b494eb124e0fc4581895b169e33b4958923099db2bf4608c4c5163d2d3e5a7837315aa131456e4b4f8a0e45a481f87a501ca2b72581c3f12936025ca718333007e4ea45824a8b885e10cc2a54769a9d219dc20791b50d621afc3b48a8b15ae2bcc5478b0901ca14241b9903e9517256c2958b21098a2bfa4adca8b0a53131454a440f881e14a454c8527151919de8eb916081db538c93d895b0a3a1bac936867719da03b412e876718221afc5a791b50a525034a0c45298a5214ac5814ceda9c649eca4c4677a2d245842ac94e30a3a33b435f867699db1baca71876701da13b433bd1b5081d0e1619980a7082636e435582f5019e07fc0c394e9031a5254a7183850cee033c67c4677820e33b21c2ce0b0df61c0433b4067a92a029c0ff94e306660f1ca478dcd082636e40c681870e021aac37d8e0b05ea53a46c18285050e019c6f083850ced378628e92df0faa196a6c1c333014e0f1c2098187050a4cdc1434cf384764b5a5dac187079205725c4c3c703d236e233bc67716b253c45c48d8897230ccc04b943697130d146f0491b830e53da483c37116e51abe3c78bb48cef2e445cb84c51725082e1998db904164b0c161443f833e07321c2c385171238521c2c11f020e360a179d44d1f2e046c8734207812e036a053c0a7086e10fc0ff8907123611b402982bd0572244448a836f04461a44812916501fa0384a6640a783fe538c1998207057a19dc17980a7070a4c740c6841124da4d8435784cf169d0e1615f82bd251a232c82a9361070a1abc3ea923d0d7e50c4578c4c9097a2bc2608ca8106de2a1a5a7cab506de2b5a357cab906de2b72053c677040e0ccc17a81ff29c6029c357818d030e1044a7491690d2e529c820916d0abe5002357c3330cee0bd40ff8207057a1a5c348869919e63044a74909f14cd029e1998677040e0af417982bf014e067c00786af299236e2357c6fb0dfe178c70d4677840e0af40ff82d30d561bbc3578b4f05de4adca27947d0d2219da95bc207182f1a5c7764b4f857e0af419982f111964a3406e46af8dde081c15f82bd06661abc1788def1196063494680d68d5f1bbca7186e50dd61abc10382bf057a07fc1778ce3169e14740c687df28660c3c33b909f0d02171c2f14677982e299a1fec435256d081e0ff94e306660ff437586e50dde19dc178820719c653f49b04ba996de2e441b88ba8a9fb14740c6909f0bce086c06f4385870a2b7c1b78aba870b0e141b98aac840f081c2384b01a89e037a103c3fd0dde538c33b82f10dca1aac0ff82d31602179c103947d28492c0633b818d07fa1bbca7182f1012e07fc19980df042e53dca748b00a89f23ac877467787fa1bbc37294e305de513c33b8471031a))) (q (q (ReplayFast.packedGroup 6 0xc4c2a644c58dca131458884c915e91316005839f073a1b9426288eb0c22256a475c00b0dca4d841ce82f5098a063447544c59572132455842f58dca002c1ce84ed00160e7c27d86e50262019c005839f160a50944ad82f5030e23ac30884c5162123ae0988067001642d40868ff105d247e217ac39106be23ac30882f501ea1c4621d949885eb0e4482b871101fa0bd417490b50f4a54bc203840b22b923ae5888ad915221e94366871b0696505c33947119fe2040c82b46e58dca1bec005833305a61c4449a840b07f2036c06f8db9041243ba410c821049a47e2410d0f1047e432a262c4c515e91416a0488210a0a3122410c5090a0e30ba282c505187113b655a8ab9098a2ac2224c44928f1103e2238441004d04c6005833305a6103c0c6860d026224f4176952309da1f7c1fc85dd8bce46ec2ee44ed8666103c0c6860d104224f400582ed2a460ba447584f109d62ed4277921909da46d4098839d073e019c1c88941043624bc491495b95fa108c58949418bc650f4a47841b076224bc041493d881e241e0c6938c81072aa455d8aad15722a0455e8a9b0d9a1e3c04142f787920bdc0ac48eb80160e7c207818d0c1a113429048cd80160bb404b809907220e7c19982d305d602dca5242f185e22aa41dd8aac840f1e3c5a44131881e0634199820702611da61e48c4105ef085c20d4131881e002c1cf81310ace11348da847b29190bc65548ab715762ae455e863f0d9a1e445a441319c62103c0c681310796208419987cb08360b4c475833305e104c6005840f031a0ccc09882ed01b504c6005839f081e063430681ff10421ac41fe855100ce0e741c8833301860b4c3b4842102620bdc04c8ce32a460bac1fa88cd09d6241a497c7891e2d248e5788ab8920f43944839063234e45cc85f49078e1e165c6188c4f096630fa466c44d08950bae21082d31b72494c0d1802683ff10dc46641318d7a1084361802b05d607fc09888cd888e1482410c40f0ef7063498e4769a46a5292207c00b073e1474a2f800b073e1474404839d0056103c100c201087d103e005839f07220b4ca4a840f030e0fdc8e4840b1a4e0dbe705836e881f002c1cf860d0a3907fe2188437026300ac020930c80cf002c1ce8391073e0b4c0339495081e04c40ff860d21ed0e168a9912704660e12357c2e9034a4d920ffc2d30666002c1cf8391073a019ca4a840f0262551431780db05d24d14348868b044243940ff8529a45e14a408a90128c1b0ccc04d80da8a5304249174131aa8a06340c383f72392102c07a813106dd103e033949500160e7c1ce954507224c740c6818707ee102c07a81311b720dbe37d8701081e362472c836f05e9019e005839d073e18bc348806683c300f40f044fb89f650a2257c10902063fd21b7c36f095e039453987a514f512be56f87a515ad0dbe54787a5152d0bd653c8add01ca2a520ffca6514ea06ac533406780160e7c1ce862f06660c3c03381fe85e30b4c87780da83c30c3c18b81e0840742c407e905283ff51a4227846a83d310c4221863483c30144391920a826351a454595430a95029e08d93e110220252033c18d0fbe106a005c0a70666019c1878413031a002c09882f104020372098d4e303ba078404c8097026207a4013892b1272131449141e9803e12ba098d4b104061c42005c333014e019c1878413030e063420a81ff29c604c400594d124aa1efc04c809729d207a4899836f05ea041c81a436fa2662a2c2b58769020e1aba0f4c30f0826061c0cf84150faa1f443df818d03d20bd41b783f112f211ec22d854a86df1deca7480b722c20dbc33b94a928310bd629280b7081d07a6187831703d2261c4958723124a0bbe262893a801704c419980a700ce0c3c2098187031a10540ff94e30a3a14a437294b112821f6c17a94e90c1a002c17784fb10410bbe0cf830f062e07a44c382ee90431dec1b9903f01ca2a0c53f829b15251dee54f8adb05362afa005c333014e019c1878413033e0634a71851d062e07fc899800b06e60bbc5c481ed0cba13ec5708adb157e18fc8a7460d8666029c033830f082607fc0c3818d29c614740988adf0c1a508c3bd460d8666029c033830f0a521b9417a94b1033e10543ed860d154d1dee35780e5152d183604b809900ce0c5c49f893d163a009c14d8b89159914a6306852903fe2b7419980a700ce0c3c209818d03fe131456b45298c1a0ccc0538067061e104c0c68131082a1e340c3877b0a121b5c1b9871b0ce623bc47488f3248e2184410852905ea1bbc1a588cd098a2f14a708be2919b029c1998067061e104c0c38a9486970ef41a5452982ca021c09080e50a522a3a3bdc333014e019c1878413031a2c24608860c8d5f40cca74895a8c1b538c57e8333014e019c1878413031a538c28e8af302620ccc0538067061e10543c68413030e07fca7185070c1a2f7463e83bd01ca0dcc38d9299207e21aca7488f305ea1b2c339460d8262141c19980a700ce0c3c20a878d0826061c0ff94e30d9a18343c685070d9a537c46d88a915aa19ce1b994e68c1b2f0c5fa83bd01ca0dcc38d90f929cd04c630680a700ce0ccc1878413031a538c0988a728c1b0ccc0538067061e105420987db2629140e4ba892f004d03b621c948280cf0ccc03386eb01da1f4449a43c1951653e21b8c63f0781) (ReplayFast.packedGroup 6 0x25c174844907762eac21b81ff149a2854319850910410eee21886330b65082e111820b01ae063437283f900160fd41e5830f00ce16041ce839f0666036c1748f1704eb04c42e3422384160bc406b801b031a1834372806700160e441cf835f120e0ba41fc8afb15962c5c58f8add0dae075c284871b0776088c862886710d6210c47982750e8618e4320860516420f2c5f5878487fb179487283bf049a44ba1fcc29315950efe5b493450a520bae1fe94a0852f0ccc00d818d0626106c37e86b70dfe082c06b86e500ce1bbc005839d07220b0c14b8acb162e2b745908641044637b214bc67b0d0216aa105c6e500160e7c58f82eb00360634a4782f10dca002c1c8829704160d7c37e8dbd01fa2c8458b854f15b90bae199801b031a07ec3728b1a852f1b943c8820b0dfa2c82105c333003606341e3841b03f6183437280670dde002c1ce839f05a64e3404c809705d2127449c820a843f2c0406d40d780160e7406b8a6683f70f1c15c841a81af063430686e500160e741cf80d718ae132461c40d78dca002c1ce8ab90992006c0c6860d0dca002c1ce839106be2fb461b8c1b06561c6c06b8c3b0f1e07ec27f895b10c623e466f85250af5035e0c6860d00160e441ce8c1b059a1b9461b86f300360d7c199949527ae035c0ea8c2d17960ef41a580af0fd907ee0c6860d00160e441ce8c1b0e361b9461b86cd00360d7c199867311d221841a580db01be2f2c04b876905ee22fc48d40d78796063429f8769003a2ed4a5580d68037063430686e500160e741c8878d08121f7c3e582eb05e2261c10f85090c7a006c37f81fb17da30ec61b8c1b186618dc1df863b298e23620fdc509073a0e441cf835f0c1e0a5c6d08e09021204445b48d75268a355a00dc63d05d60bc410f8509130e1f2c00583f90f1a063430686e5073a0e441af8db903aa07ec30782970212006c5fa8c7d0c6e0cac467401b8c7e1b3465c854f107a32b4431948f11f2006c630463f8e361cfc87e88ef077e491c65c863718050a5e150829717fe300c5fa8bf10d9a523c9af863b17f507ee5f68c3b186e306c31b832b0e2e1b341df88d911c2236c94a883711521de40fd866b0e7d18f60c6833301be0ccc00583f905a646ec17582f1043e14240c6860d15ee002c03394b5012e026419983f905a60bac178821f130e13fc3e5878d031a1834372839106be18f44ea81e10a5118f6284870102122bfc2a78c79097a31f22a7c3bf0c7620f447f93ca843f002c1fc8409031a1834033839f0666153c50c8a1b0c7a30040e094b50132025c9a78db9043e1adc02086ae8c7b002c1af839f031a18343c682f10a9e0e4463f87cb1976233441986e5196e0e7461c898707f20a8419581fb03aa07646dc86ff195d153e005839f0722153c37284c91905153e4c387cb0fbe002c1fc8409031a1b941cf863f19a6153c6dc87010966330a2a7c33301b60c5c005839f14aa295c1ce8c5b0666026404b8bab269e153c6658c070cba31ac31e82a10446442231fc98705e20bac3e587df00160fe43c6835f077e1c744ba88d90c7e1de447c886312b7042441e463f8dca002c1cf863f0c7629d44ad8c69291e332253ac00b073e0ccc58c82d3291e46ec5f9497590c24a544ba498785e20bac3e587df0f1a063430686e500160e441cf835f14ea261c46c8861252a29fc2848cd112ea320253fccb518f61c7441e8cdf0696038c2928bb517b529d666685091961261e17882eb0f961f7c00583f90f1a0634306839d07220e7c1af833305a6261c53a8a7f0a122ff40ef8db90e0212f464c4a7f8fbe13246594a7594fe14246298c0518ce334464091bb044629d46634a7f986a2ff462f8cb518f646ec1118cab14eb1904331498780160e7c0c6860d0fbe261c36886cd19650bc6372818d0c1a4d82175c2f10016102417549878f1a537a175c90705d20baa4bac00b073e0d7c1df871d069620f466f877901c614945da8bd317d2523c31d8be492b71b44a6f48cd8e3a218494a834b107a337c4668bde85d70bac4a048cd81c614945da42f1831a0ccc17880da85d7002c17487cb0fbe0fe40c6860d00ce1bbc1ce839f06660ff42b480df29420bac35b85b285d7002c1cf81ff07fa025c04c80670dde0ccc16982eb246a2332178c00b012e02643e587df031a1834372839d07220e7c1af833312220bc44898ab91562153c259870115651276a4d849c9283250412082332195250686b8237220124f68118237203523ae37785b281cf039c08a8109046e40223e2c525179a17761e5801c8a9f0f1c5c48722893b108421893070b6508061e587c5083504c62fc8bb880cf019ca2f800b073a019c404809b0de204c419982d30402036c1fb91c90d721272100c02b04011316219842f07920f2c2a741e1a9d24d1448d9251087611040f042f5a0f20934a65406786660bd40c680df00160e7c1ce84c5127a0bd40c6806711d61774a12811502363e941248fae8bbb002c1cf839d098a24f417a818d0dca04c4033839106660b4c04c809705d2177448d94e926c20454073824d243924f655d8a670a122ac2475c18d0262002c1c882d308120fd410b938d012e513c48d857b0e021bf422d88eb0a9d248e08d913491d74ebc34b8e308bbb014410b8035009223ac1fc87df0bba4784110920b08724d3a475c2170836)) (q (ReplayFast.packedGroup 6 0x47dc098924e813337dc0f68639042e010418583090d76083404c924f051e11c4098c2c50fba04c20ffc6c50d6616cc6fb81ed0c720104362830b0436541a0f6c1ff03da37dc22d95131c6507fe0f68041227601040f68df71b7e1b1c359849905fe0c3416982d903fe08340158959009907fe6fb81ed0d8a1acc30285b303fe01046df8e491b66315487241ff80821acc17f821b08e250f42b6893483db37dc0f68e39239a024c0ff41ed83da38a204ccdf72966083404c41ed9b4e37dc18682170612058402082d505b24ebc07c81ed1a7e48cc6c841ed9bb607fc13191cf03da08bc11b823f276e37420ffd1cd086a117402084710d8a1b04184865f0cc200743e582c50436498a0f6d1cd089a0b6416a830d042e0c240b08041275e03e46968d7f1c42042497941e183c204bc0948d31201a34720f0cd351c8a049c8068d8681bb03f40938a628107062c0344041810603740f08e07008208fc6ea40dd81ba07863458083173a010206ec04104922cea041c0410d22020c0d3874481071a44020822f010637449db8d12810701041178dc1276e33d411f804181061a5c04180dd042e010206ec1e10106037436286c10d660c2417f81ff0d2e1a4434c85c30f0a1c340f693b70b5a396c7308ee3189a314462786410f36302c15c8c2483db020c34b86911cb6020c34b81e103da34e41398de483db020c15d82bd056607fc06e869706121b0434c87850d2207b436286b30b5a3b8c17f86b30e1a31746318c650f3639820ffc0830d2e01020f6c02b28350786041869701ba39720e3c5570a61064e22f9473032611aa041c0dd01060c24185828728e633f2041c0831bed04ae45d88c48107020c672808301ba3454686868b1a262d0c67a4083810604ac71641318d660bfc49a412b81ba38e43458dc91bb61a8c71940f184b62aa2073c1d91af5020e07880e700563d44311858f01ba199c0418d3f1a7a34942f98d4a8107376c06e86670106492c73140f19c5a037407885d70d261a2c095821506160c24146830d05b200fc6fb89b5122e24540df8aa882570c2c18486c10f0a0a3471c812b1c66165c6e4412b961a2b1c3208b1481e317442e140e78056363a06ec67f1c59035e3cd893a813300ac6c540839ac2019e46088010b790106185830905fe0c3494b400b80820ccc00580de80372c1c584878f1615002e005840700ce010400d86e5073a0e7c199945f01ba0ba404140979da6046c74140678082006c005839f28be1472020c00b00ce006c020840b019e0ccc91081c7296a0fdc0c38391073e0b4c0248bd70072494c078949506dd010600583331a42202400d800b0082507c20486e5073a0e7c041c4fb128213b2020c00b066634840204043a07a1092020c0670dde020c2d8800b07220e740338333008607ec0419221012e0264404804100361b941cf835f05a61adc36186bd0b0216140f082f701ae0f2c1fa943107e2039c095838481cf147409881ec81af0b4c6dc925303dd020e169833300160e440339221012e010c04c839f073a1b9400d8041101207ec06b841b062607841e483b125261474041813114cd020e1cf839d0722020c1cf851d0d16039a0f6c51d0a0a1f1410141c18e62265a098c4fb1281035e1fa8217043e246c9a886fd06dd010e19980672442025c04c88090082006c37286ef00160e741c8839f05a6010c1fa80d70bca3eec6dc849d24a6079c0138449086e18cc10540d780160e4419980672442025c1cf839d0dde1b9400d80411012010c10b891b07ea488416980d7062e513a06bc6ef073a0e441cf94951b721c0470583bb16b23952021c51d08360f241e583c729d2010c294837709f64682021c30f062617942c085b30262493a020c067066607040f684710037019c377800b073a0e7c19982d3031a183400d80d7038252d404c809703da07fc021877b008208141118437052e10c4013841b0b0a47942d642978626127493380268447148464f857a840b0c3c102841a808707fc03380d7296a025c04c81c10dde002c2238441269e16cc35b85851b72010c1fa874c83ff113c005839f073a063419980670036035c0e081ed09d211b20f6c2bf0bae106c187822081af002c1c8833305a6241c04c809703fe07840058223120e07b4174806705e2035c3778297077e1a2c2d843bf831a167487283bf01fa16821dfc24112790a5e0c681ff0666002c16983f5043d07fe199800b031a006c111890705d2019c37783130d6e07fc20d41ed831a0ccc06d81ed031a006c17880d700160e44174857b01ce09d627b934483db0ccc0c6801b03da183403386ef00160e441cf82d3120e0ba467180df0d62063417b827509d6148445085b321de1b0c4bc84c484eb02dc5784223831a0ccc06d800b05d2019c37782970b0216cc033833300360634005839f073a088c20d83c7052e16041e5830f04e90eee35b8fbb077e16b2111c00b05a60ccc0c683f504461c0410f429780160ba417880d7031a1834372839d07220e7c1fe422380160ba404b818d0c1a1b9403386ef073a0e7c169820b089e4c1c7dd91d484174ba420e40e781ce20820ffd2db0b6507b60f686e5154907b603386ef0016088c2c081ed0b92241c17485b083db088c14b82f101ae06343068333041636e406d81ed03ce019c2c086e50dde002c1ce839f0132) (q (ReplayFast.packedGroup 6 0x1ecc519489d9426082e374820a9133294c3ca8a4e85170f5c1454807820e1e3c3d3879521b6294a3e1c7a712751e3e3d387ad146119c64b087a712a914ee29d84a68ccb1bf438f8996870b0c741c2463d888610e43ee833703f619922fbc78f127517d63e189c289a7134c4d445b18842009400893dd0dc216c20e4c6a5039112e625c8a4089a726843d389a6897328fc3d389f6891b110c220833b29a6105a15dc2bb149229143d389fa82df05bc49b4485890a1e7c3d58a56890b292c3ca8a4885770aec50187a313fd0aee3d887ab149d05be49d87a3127d05ae0979322820f3bcc15d9147090a43ac98b87ff020e464c2cb8d632239041e08390af057605ac7218e3f02de110c218860f0c661a2c8c74485820e42bc15d816b1c8638fc24291930c7a16948c74485a31e05bc08390af0576451c2de87fb110605ac0128011042a51ac0e68feb0b1e239a15dc0110032478c8c7416b900e451c0b7810722d210640b54227883e24ec26984b9120a50c4494416f82de390c71f810700221534779416f8576451c7b8822f00ae1fdc8c7816f0cfe1a2c8ca919326ee44720b7c5f70576451c44c843102de464c44e91891b2a460408a897682df3dc47218e3d1c8238fc11780570ff6220c3ff87ef02de0d7c2218431083e095c307862d21d64474524858f24d2066c13284250e2a089c244848d090a17d4a7f45f78576451c7b88e431c7a390471f822f00ae1fec44187ff0fde05bc22184310cce22ec8c982570c1e18b4875911d0b1e4bfc2128d590ce2123424285f50bed22ee33382bb228e22641178431113a46246ca9181022a31d4244860b240d22767b8845725da447244cc107215d05be8b48107215e05bc15dc011003221ac34b82bb00923c2a0b7c41902dd222e0f185c690d324cc31d894282df05bc8a347e98dfe0c4c18b86fd0fd1219e48c8361123918fe221843104aa18fa0fec32b03f9218e378849e8fdb066c2f992b4820f041c77944af886210e423542ef85de24aa083c4410022008c0839169095e4f9c2ba87ed10c6033c04e839f25f512be43580411212041c8b480110046219c25788692542222c8c78d6b0571222e08d918090d710c421c846c90d3040c7cf48678022107c01180cf2071218e220841f0936127c37493e68fdb110421894a2820f242408f918100461104083905101ee08b421893e70aea1c9428d86e91c86265a030c0050006471c4018060837706e40e18026834b009c3f681bb0349210e01b8978907b0c148a848278232509a410c0a11c2e0272030c12700c11da655581130ed1207e01585a51dd9201e8b48245228d1fb621093428fd719ac124826f1f211ac619e86b0811b02343a647dd866e0afc94947cb8f1e1c5c9e647c587b2199c1528a9c898f2cc426384d3186d1f0e4e687a713950086697802105cd1e1e108802b009a003c19981c88ed33f6c55541fd9b2607f2040c053006e020216fc3c9078e28020d4c6d903520b7c9d887688ef71f6c944433187460cc20d7c1af23891da614994d88243530c090881f10d10d566ad83548ea7040c7cd413781ca04da037d33500dd1d3619094d68e8f14247cd4745811e022c4a8470d8db606b46bd46f3865e0e7420a46e58cb607ac33045898b12171421080268daf0ed40eb8325265d0ade11f82b68d8f158c91f46c5892a125c50246c18ab60434062934d0002201a35ed47303be501235dc7ff262d1ade24480428d63077c1d846af8d2211c2175c76305d506660cc8dc48d4748142f844ef89de1c8429042eba942148c175468189060a5a081c11b0d02040c8234193832611c234cc5eb10b51a06340844d021a040c807857502321a641b691ed248a11c44f1869708764f9c98f92590d4641ac822905f207615641248ab50742542a351c73308e21a5c33385eb0f8640c234cc10320951a060868103201e046434090630d321d8c82046998aea11349f3843b08d51a060868103201e11342ba836d23da4914235847108761a2c9f3906920ce417492c8ad08cf71a2c2384673a46a346a32ec5bd239647ca325c44f23d518a6182830102c10b8604782e08c3f187c314844a8c7f183c319463d8c1e095c0f44637864630f2318c7470ea6265a307c74f0ebe265a306c4db0e6a4c6a0fbc1d7053607da2e8c1db0c8222ba09bc3bd253204dc41388688b930f240b045c389b611549cf450d8926143444c889d10b6220c2f492d9254516b64bf888b276a143a2d0c4db1939167627b80f28b0b1cd43c389908b03092403391dc8a9f13c44858fdd02c1150e38d834a89e7116c279844a8a6308cc8404523888a4c849a545078d06084a276c45704de1dd432544c5a9f6057224ec44f23e902d605a80da8893163c3f5441d889e47c2203c73b28910ff6129863087f3299453b82a514d9061e0c393ce87e30ca40b493c487a70cec38643bf879647021ddc1770a0e150c9e443b187a635da1c2c6d906f20b7a1bbc6e32a090dbe3df839f08290bde1cf87d108290bc621585530a450ae615c8039006e380a15cc047009208248e442b3845e0a5e2c780428417145c24c4205813233f2101cb27097e2e820f6c5eb08b22632098c237249502660f68131013237dc10b8d3908b243946ed81ff8be609cc11b88e4826302646fb81ed0c72010418583090d76086c0ff84712a26) (ReplayFast.packedGroup 6 0x22a046c0ad1285022e1fb835f0046031c0c68441031603cc19d86fb003214ec060831b03aa493448e926d0046004404f844101e602344c2895112d62744072808b0e8d023616680230022027c22080f3011a1d141ac850912ae262c504832101561d341de834a86b31d4c072890c811b0b344b68967128a25bc1de8321015602341a5c6f923b10bce0118011031a027c220818b01e60bcc484432d8d6624d209bc9370f5224aa047c08f124104860478921020e24ec3d280ad004a004400c8023125624240b284410046062c0c680f3121a250c48281370242247209bc0ab0796041c3d18937059a1c6c1b983bd069604dc4328525065a375c328865512660cf60ed891682430f2c92640ad824202b42fb8106864f0cbc1e28391082d0bf6221844106260f140e042bb883e234a09cc01100320aea056c139143604840568a4e857701247764139824213245274121820e0aec09c82fd018e0c9c19e90fb02410cf6083813905fa031c3c882bb21f61d0a193ca1b0f22284a17ec2fd0f221e4c51642fd94921e745194139813604e451d82bb0676108c5508a1a8273026c17e80c7141e04e4a4d84b08273026c063813885fb041c3c982bb0676108c17e8aa114190bf615d833b0ee2009400880c724da274417e818d241e07ec90a90cd0b9e03b44e289a3142219040d690e885fb031c19d89d1059700940088019242a43344d1804b035a3aca15dc08f020e280c3c880c713f627b404d89f4811f041c04787710f2a226424280c70136286c090c423147502b626a812112c5023e056808f149e135425e8963293628a2090c6a7097a28a2056c08f14ae041c210841f02421a9437085cb013626a49068a410f6a292419282a503b227a437b853b2a0a0b341d98a2912c602b49974121811e28ec06384231435031e008841f00462302047c1070f5a023c4b980c7011e1f0c17e81210576039c29d89890d5a54141658957097e2822165c42312ba12d451042bb8242041c3d587428243041c3d586e12a0a026c2428a1312be14ec47740e7947a108c50e409b81360482063c08f0f86039c90a808f0f860bf407380c7045e04841be82bb0b9e0b2c4e389a5064a06a493689d685971b54308842305950bf620f86e311e61262165c9c51346284414a832503ae06ac2be93aa85771f0c0088019241e012c7764139941e132c4ae41218d4a17542d840e7820e1eac4bb40c7811e1f0c0128011083e006401188f312d2026c2818423123625b2057c6a50153249421189308137188c2d5408f820e1e9c1ec801100460dfc0478087018e0aec3c78899118a026c04e89612616027c1ac817313ca0ecc057899507ae14fc32880a8815f107c072812109fe126204dc107018e1e3c44c88c507b20aec043837f0f4e039c4ca816905fa0edc04d86a713b60cf451382cb063a535c4f286f9015e212c426872b04e2215441188771312149409c83e904d217d217ec169010e0dfc0088023014a285c1ac850913ca0ecc0728120818f004401180c706ee49b405240c78022008c1f040a9897202a437b81070f1e226446283d90576021c1bf87a70842107c27f8497241a279416683b3067a026c4b0832702e604840728995100e11f432a8a270bea02b40ed82fd0fe2031a19ec08706fe004401189db013a0c74a6b884b10c2150c4ca80e787ae06248db40a98dee041c44c878f07b20aec3d3841f0932484c37893c71312276c51385f505960c74a6b83b503b6212c42a80af132a0f5ca33408f820e1e9c2208431011e128442f81070f4e126c05483d113b502a6083878f113223141ec82bb06fe1e9c210841f05960c74a6b884b10a619c43538a27093e1be435686ed131228e42fa83b501ce134c921833d097202a40ed885490a70dfc18e94d710a61fc408387a70f1e226420f8173093e4f1c51380ad018d217e2908a170a123f823a1ca370846284a250c08f12b2126c2508bad0a12042450e88c51f3112864ac8fe0811f023c93681070f4e0f44250848f142d128620f86f109410f462208431083e218a047c37f020e1e9c1ec84410862108420f808f09fe147c2908959057622644ed88c505960c7436c80890ce21a9c513849f0df21ab43768989147217d41da80e709a6490c19e84b903b602a442a885f109623a445b83850b2e1d0c457871b0c720f444f240a9815202bc06d81891329039e1da86f9063a0b2c0d681d705320e14425884d10aa21dc05480af07d226540b283d72221023e1bf81070f56023c24d895b0e8a541490786cb0dc248542e7848f141e27444d18a11063a06b4073408f8f4e276c047849b142d1d163a289d10112255a4adca13011e27624acc4410862107c29086e3093d1ed64ac8a490f6a28ca4acc7ab0f5a28b21acc421083e0d64176920c918b110401180f7118a03ca44cc8990f4e1e6c52b486390c614824aac6fd0e3e01044cb493d883e126249cc6eb0e4a0e643b345ab88421b842ea85aa8393009400881c903a112c62588a208f871f0c083453b883e14ea48dc6e30931245621089078dc216ca47fc4210b5616cc2ec94da91f31b7c38f876491e7041c22084310022107c011897d0a421e9c4bd88c186ee49b437188c091df12d451148cf888610e4466c3c71e81231629f82709183027424f4083803210e404148bb8e6249a23c7c78f149e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10442048205124a24ac4a18909126e1ba405580f70d921bfca0a887b01d903de22080230e4a1d2407b909883b70a44045820503b61ba43328943056a022c083879905610ad615a892c8417022c20f820a856b022c20f820b03b50a8620f889c83b7020c49241c188420d2c2e040838106022c21080250022107c00c80230382041c0ed86fd0e3e0f2c15a892b057e24dc15087af0d921b7c49d42bf81161c7c37e8421083e010436486df044d0ad604581db0382120c9ed8929057e24dc04d82b4857f022c0ed93db12520f2c0e0871f0dfa020c210841f05421b2436f82b5896624ea150c08b05fe081414882a1082a0e8448941db8382041c045894303b624dc3cb82b1a99e24ea0edc4830382026c15a41c181160094008801900461f5c3e882ee81db21a472b40ab85ea0d62041c4830116009400880190046243c04181c1128602ac49b80ed03a31f5c3e882fc81db022c0838797127648942ec80a88157022c15f87d503b602a2041c90f01161084055804124861f5492e863d020e24ec04181d10cc9020e4a180ed0f324994041892c8157243c241844308720ac432d80ab056b132449d42b1919e0ad419b808b0886108400c84390f7e4efc20d939724ca0ac215ac443084210e415f82b50563197c93185cd0151076e2eb86210d35074604586eb0dce1aac15f842124860104012801103821f243dd863906be0e8430781d1125e26f44d889af12d226ec19181db05622144457408d8612104a045c08d06e621ac045802500220064011878d121e24fc17987d90f821f6c2d5892b1286248449883250daa0be41bf890885f31c5c1dd890885e721ac045890f127e1e3401280110032008c49d832b0d9a1c1447187f305e62484484837f07e2243417c892905fa0dfc3c686cd0e0a238c3f988db1152107c3e389430e2e1f2c1f687410982249408889050c6e234c48c42f385e621aa1b9c86b0d1e023217ac5250a4e0bd4494432d838a0cb21b7c18d23bd06b64878919035a24c21acc52b12190d2e2218011003e006421c80230dca162432d4335921e24dc1528920865b1084475408b811621aa193c71d06433e9c9b542bb8a5e19da047c4211115022e49f808f083e022c25785730ada129c04587d9064224ec04587df01161e3425e84c913e2282415d849b13a6021c1bc86368643004400c80471dd90c7e220841f0872129c17bc979017e152a17ac41f017e12a2047c5db011e0234179c7df004a004400c802305f9023e047867d05ea006421c82f3241653ec51742f392420bdc047867d0d121e342eb85db0842490c17a802500220064011893f126624ec49882f306521c1446c88b10512245c2e889430f8e0bf6113892a85f3107c51a42f78bb60bdc0de8921127e24640d38d9712750bde0d385d70bb61084921808f0f1a24fc499893b1262248448986cd065218442be8705114a166a17ac93f011610c421c927085e7108436586d50d9a16cc51c4139871204e2170c44507dd0b3670292728327064c2a642cb82ca0be2030c0fd00c10af610b86bc85631b741704201883e13ca0fdc3cb06dd07a619a82f683c3048c0f04193964a064a0ebc37d070507560628dde830f0ce40c340b181622e420e6c45f27dd072e226921683830f2c6fd408b8e66022a0d5c0fd1b7506a622f84aa8317034470e416f8cda452209cc68d039504de7dd924e824304349a640e78ad221ca072c6fb1af1031e22a84e481834aa48dc40af822e3372056ce0528dd02ae21085d2811b24fc045c08d011605bc083408b811a023c04580ad0882107c21c80ab066e0afc3ee883d0836294c1e48e1309520392055c08d011e022c05580af06724a4c34b813881570234047808b015a294c05589cf018e07ea055c0ad015602344d580e713ba294c1958041011e022c06083390242106c20b82bd06be06a44df412185fa1bb42648a1c81cf02b40468a530082023c045844308820c9c3778731132e0c6400580c08157023405680ab14a6039c26a89650d4e039625e8a2a818f0ce4060c4d512c902ae047808b011a02ac19c80af9276135448240aba52602a41e586871bae1e147279212811b031c046809b813602a2046c0c7011e0cec37d808b015a0234246841706120f2c4cb86e101cd023604680c7011e02b405590fb01cd02ae045808f0676080437d8291040a18fc05580c7015e0ac405486e124da23fa057c6fb0522081431f82c304a2245405440ab818e02ba046c107004a004400c8023026e023c19d808b0136023406087dd0156243a060c09b00821bec047808b015a110c22080e713ba1b8c19381c0815707c4047808b020e11042188025002200640119293057a07a40e6892b1262244c0d5861105ea147c2b190f0811b023c19d808b03f6026c056808d0906108c07389c707964a4c3ee8417057a26941af80ab13750236047833b011607ec04d80ad011a0ddc07389c507964a4c3ee8417057a268c1af89b701570c7c0d4408d811e0cec04581fb00821bec05680ab0ef6265c046848d12ca253c4a4835f25260c7c0d482bd129902ae04d833b0dc60b2c507408d8642023c19d808b03f6026c02086fb015a0f4c3bd89970b9e12341af890f011a28f44e3929303520af44dd408d86421c340eb81d91391022e0478121088210c419d84af018e1484179808d065a) (ReplayFast.packedGroup 6 0x10c41b381d718e20da463b443187b231bc1b3442180fa00b465380a4883f0f5c9df43e38b3e0282057c739015e0f8c091945707190efe0978113077d105e2628068882b08bc31742dd85ba122c06280a6838f1ff441f882d0fee223c08a812f08ae071c34f441380520e0a208c12f13f9103e20c8bc888170f7c67b43c589260f14a8f41c7a2d6071a204c02927fe35ca1f8d2a3113e4a7a1f7c2590c5d0b9e11b824121fd032601682e90192230a0d7c0cf005613c403e946d1fba0b9c0d743ed823e509c1f5d20325810fa6150822087c313840848c8a87a71144278820a87a300ac06791e728ee04fc5d742798052421a0e0c21b23ca013c92b8fbb019a03548e4827903810f1666c8512877f157466d43bda57221c4a3840ff8ab603fa1ddc82d26510ee620c8a88876f10ec1df8660876b114431686810a310ece09e94e88657085419543af93aa43ba1d1c07d26090e7e1f3856303010e2608a8ca88707014c03e802686ff3a5c084892686fb042474b437b847e0de61248ebe80df0a8c037437585d22cfa1b9c7f927c50dc608a810d1fe10dae089836a86df04540868ff286d704347ef4363822a044c8b84361aa4a482a1aec4512a550d6e3b1825705d20eb41d783c506b90d669b8946886ab0034a16432f8bfa0cba1a5c47b094d0cf6157816082330b7408c8094866b096c5b940e78ad2039a198c47f081d0ca62308328865f13d40e4432d8d0a46f2195c257226d0ca627a860103910c9e18c831302b22282191c3df1a650c8613e914707c644ca18fc4eb08c6072217ed0d3026d0be603e8fdd03b50bd62a594130a890bce118912085df045c363427d87be32320ddc27d05860b141fa825e802300440dd41a580220692040c01101010afe008861e8577004427742b5802219ca158c01106a90abe00892c68547004496e40b5802202d2150c011269d089e00893648417004490041fb8022195a0fbc0110e0507be008872083d3004439141db802237c20e8c011261d0726008844a837f00440df40278022009a0e2c109201d070692991b08017002c95d41af9afa4aea073c0e70a3506b6397835a82e31bfc9ea416d8246054c964900e8017032c005416b874653420b4c1e30b9a48aa0b3c53100ad041e0b3817102da05a459440f7a87e44ca06bc489091e3f3a055c7950f362c7a054c4512a563a6a04dc25d1665023e00883d525b9007600891c11ab60072046c5750a39022e01c81ee810704540b54025a33a452c335919e80470c146fe401f8d9a0ca4943870480334e0445e8d1e80230044435801f0136006400fc20b095d0066054801f0022041c06b886b01161b9c00c4011895e004404584430842107c21c878d0fa61f3c3de801f004a16dc32d808f0652008c16986eb010624dc4a18869077202ac1f5835f01ee18c436487150e4a1de448e88fb06c6491c48986cf011903de1838e0d1cbe53441078613038a177a055c875252a21e4923801f0772023c1948025011612bc3e9878d0e0a1a7436887790c760a82041c023003e022c25787d3002203da011c4af01161ef44a1808f004a16dc00f84af01161ef43e9878d077202ac01180830e3a24dc48c8869064102ae047878d0156246446e801f0772023c19480250b6e12bc04587bd0fa61e3449b8869123a1de49b58bd10d4223641ba88b1122616e4a6a833c8157007c1dc808f0f1a2464194836117a1023e257808b0f9e24ea012c4af01161f3c49d8025011612bc3e98936804b02ac49986ff004a023c00f84af01161ef43c68421083e250c48c890f07724dac1bd88e106ea219c41b891305aa1c94a6a86c9122e1b9c0d681f6811f00940e086ff003e12bc04587bd0fa61e342218421083e10e404785cd0cc208143a581c9123224c44898375035d072600f808b29aa0abc43391328383007c257808b0f7a1f4c3c68011066a008c04780831286246431c83b3064d03de19a833100450096257808b0f7a007c37f86eb0842107c16986c90e4a009438a878d01ee236494a894306e21de447e891681ef022c37f86eb0842107c16986c90e92007c194878d0e0a1b449098924815712bc04587bd0fa60704499408d865a24c2041c08b123a24dca6a829d122d00961dc83b313d5008e48982a3126d007e0088920803325544a140118156020c045892501ee0044a71832f03f6241400c81e9082a24ec3eb84c1063e24a200cc0ab0116004419781fb1286495407b8083124a538c04689090882107c21c831107923f747098191121a12a428b82bb1251004607b808b010624943748909015610c400884430842009400f80190872008c48c893d0a2e24ac0e881c906260c241e29227123a09741b58c931225072607b808b0106249437480ab020e105417f833b0cca24ec3cc894281ef02340458083124a1ba40558011004a0064011839f08160e841fb891301ee24ac49e8763125e072411340f78dd2004420f802306de145c481408d8116020c49286e9121202ac210841f011a0e8448980f703a2076c20d83130d924e6490941db87420e7c18383370c1e536c49741d18116004401280190046074207bc08b01560bfc184804108361f5c93b408d8842107c20c80f701da1b2417f808c81db0c1c189841281570044041808b088611042108025083e006421c80230522076c3ea87bf0fae)) (q (ReplayFast.packedGroup 6 0x4d0423885511dda38c48c1918f015a136c12587752842412c8b18535021209542d688a6897347f43e6449f88b2127c8bd84b90d22113c23885511fca460c08d84db0a1a4fe225cc4b922f5127e24f91fd097343940708ffd28ea44b224fd1fd01c246720a2c273253503360668145097215ac24f44b98c72183c2b584b88c1f1a5c01491e3043600e4310804c8ad719240af86650bb2057c33843a39da20b367778cff19f614ba0afc575089a00a406792fb06da011c1158711253a210c5a24145a15203340a282cd02be175476b415f8aea00a406792fb045615ac2d9815f094e2d120afc57509d6116c43d815e859b43941668ed71a1e342c2978f06859b15d40678191024645041208f5516810516776857527ea00a406782cd259a0e8c18c86fd028a183a2d9c8d10e160282066c5b3019a19942ec867182623afa332ceaf0c8f379c75645b3819a184c32484b99d4604c475240cd8c26191c0668fa90aea11c434585b31f9a090402b8d5d1abe12e47f345b39f663ee46a88d4f0a5d03363098647019a127e24f85b30c3f379c84045b3826241f224fd06f1bce41b2066c44d0aea0db4235871108e21a2c30f894727ce49ec3b0931f199e4f0c24f86c30b660334081865794e6133c53c40cd8aea1134235927b06da1c449f3931f168a202406684710d16010425d89d504b624bc5a58bee8c3f15d4238868b089a11ac1b6863924f60a2412d892f0c3e09bc86a46418436190208cc0c3023119262ba94f48c8f184c10d86390c831a5c02684710c4215d499c463f8aea1aba309c4590c2518f634b820f005647948f18e1108e200e42b68137219a1c1ca8242138d1e084a31dc573273918de106802b0d2e478c70880390c4118c634b8dbe8c4713c4272451789e2145a310c137068249d200cc66b00310a2e0e583870dd2333c14542fd807200dc17e461f981213442678b2d06ee303a145c28b0a8d15de1448ac282bf15ac2ba844d09d6116c6df922d12e20f5c0af848485170a2c2a2456b8d1e15dc21d93d0828b159c226845b09d6521c2a28145143e15aa166c2cd25f5183e067821725f606441fd81628803137c26e933e8583183c163413389ce04ca08ec48b02390116106802b008a036c128820d042e0c0c18084010581187618894b88c2743940ff91168c1f10047e445fd8c1a455a2fbcd070a5d132640184c88beb13dc0e445df94f2130452c45db9bce3b2a0f9c3df03e514b6a1a81270a59062e0348009031517666f38ec28ba3174473845d781fa3a5a2eacde71d91174e3ba8ace8ba3379c76341338bd64bf4099423d89e20be2077c345047a03ba047c6fd011d173611b819b25c6015a2e5d15b04e644121a3c34729fd093e12793728b13162478645c7824e4a0a2e0c3151b0116ee70090728b73040ca6e45b78ff24e8a2d8c4ff1d0e046c73e45ab8002018a2cdc4290545162676581ff1d7115fe174825725f210845d7925b1c320d3c3af83ac88430ba4210457d85d200849488fdd19de089418d45218a423d9a2b4c23f27f115360158d7d0089150e2708109280e4f7a280c501270114ee2cb8d630d750d561248042816302c41aa4521a2fa16f43fb88030ffe23243298e1f0a4245f2297c2490972015a296d1cb16810916122921a8a071f4ca3f42318eea08c225cc7ff0a061fda21cc2950871125e24b84bf097114ae08d8735254a42743fe842b27e112be06784af002a4b3a293c26504de448a290ce2303b245fa28dc80f28151436117850c8a2f120c27245038ca6232440181d889df13c4277433d867a242a279d43b0fee431a277c90b1fba54d4695433d89e2014c0168fdd067913b62cb8dab270100662f5801884f30c6413c44e5a5223f746c28160807f0c34185803f03ed134e244951c899b20fc96044c98d3224042968b40895b4d5c25644c789b617b464e44c585b6205c05244bb827e0d3c07a44b9897a2d321c4c4db071112ce31493ce8107115c04144b188ae4bb224bcb4709aa33021e1c1271acd0ad624b849505690766124866b0bd609bc22c85810fd647cc4808b412922191c0ec945d00620f0c42c44af819e0dd2255c26704660dcc4c044a980ea04821e2c1152746480c1e2447ba48248dca1a43dda5d61e0c39481c8877f0efc0898ca4855748cc827423184ce17cc254823083e7091459e413584de19b422a8775000e090498b92090ffe1fdc0fa81f30ca6232440182ab08f619245a083dd0dee15fc2dd813510b10466247882710220462254c8410c91092e1258cd488c3131c23044a18bf6171a246c26522610a6e54e848d0f8a0a6a246cae905322b22217c42f190d111610a942a852b0a540818fe088631cb421843b788ca326a175c445076d05b60a4816c803f1e9c00f42c985920baa1b1c36314d5027e016809e890b010430e41a9835236fa23fc2990dad11ee33684ec853f0c5c189828502e10a6e14d8ac0852b04240818f9885270a4c14f899b052a267214fc29f053226b2149c9b3133e0a4c4e04461988e2cca225c6bf242612ea0d8d0970362542c3d98b20801b00346b6444394b62ae42668ab08883008c850443988722e7c5b28299170910e621c829d05362d7a21ccb5d054a2e02218c999255616d2055d5410156545c57543d7832245bc0cb436987ae00721a6c34d14f50d9e0d8954083af) (ReplayFast.packedGroup 6 0x33422c8ecb1d1a09cc2d5812083b33bdc1eb8ef8832b002c0a58eed019a045400580ad041e0f5c7658489296e4b4c6a991648297033400580ad168601167648ec50d2e04542b093a309121ff4969951d107e3b1ca1f851326da3b0430586111d9e09442b68c44801702b40668291012e017431c802b01320b3c0a58115008a462c31e81950d2e478c0058e11005e0944061932b22ca52dc894414b859e025c02e8639008a462c31b917c808b0a4404c820d04a61a4400582c3058e052c30e83f503b20112167c02b019a18e45a18415022a0b3c31e91e31c2200bc061932b222910565a18639059e18dc88942cf9686445a12ac48925a502b606684590c7214d41678429022a1584286869709124e8ca8e92d30ffa163c41f85130e6610547568ec7015a162431788ad04aa3b3c1778ec0882b116431c8b43249610542c4450d8a1a4392214ceb502623b12167c0cd012e116402e86390b3604542b086130d2e086c02680c327461fdc3fe8803105a06141ec82c504c610a430e806301b600bc167459ba1c204c4889456b8ac2045424d93a30ffa20b40be812301e63e4c2b4c48f14dd14d631c8613085e14d40988ec28a6b18e4309842f0d2e033422c8ead19e22d0ca5b924b0b123ac41178dbf05923adc3608e7e8a1b04c476444b7a6720132217c60f0c81103688f852321ed0336217805d019a0a4410280970c721034129869100163a9a206c097081a12da264c11f0e765224a4f440d885e01740668291040a025c31c90a9081a420431e8697214a429c005869521350f1e16182c7078e166a005c02d041a002a217c05d019a025c31c842e896f3aac5a18ea4885f3a9c0ca90a8881b3a9c31b90a887fb123c7cd428f89ee2784691400b858e0b0c1e38429051e0c5c0058cee82970f1c214814a832b0834015819487f7325c8b442fd982a04020f6c34f1fba09d43888c59275d065634b91e305fa384204bc097032a17647684133a5a24b0204bc13302ca017404b863903da3bb41ebc44f07f90656099816500ba025c0c781950c7204cc0b2805d012e0f5c0c7914087af01740f6c2530d220834a9f9465058610341fd814b2a22076601c828e836727bc1eb418f86da1a2c2d2821528b2279ca8d891f085d052e1068253005606cc98041338266063c2ed8133031e3b640ec814b02ca017404b8133031e3c047838697041e4bdc8b286951d950766099818f0bb63b6478386491df1063e0c781332286379c88c418f82ca017404b86390a1a1f32099c13301c207640c7853483b3052c0ec8d090bed07660a58b432205063e2de87ff0fee232426441338bd6059402e80970296116401580e1026613fc244818f06da085470891d113ce003c06780b7005e433424d84b70aa215a426d94ef0b8621740f688450e6a232440591471c7a39040ec45698cba44fa099c0e102ca017404b802b0296116431c856906da08548e889e7001e00bc01c90cd026e199c020865d228e44fc2ac81330ad644f46fc90312692494a2b5c5eb1eba4e1c899456981c2063e0c791408a1b0834015836d23c6479434b89e70072433409b41b383ca0a3a0a5c14b0ade116c9de850d03650b362f59526829706cc0a582cc836715a42b7845b02964ef40d945698ade052c0d994f51db214d65a18ebe829701740b2814a89931164264450b81924a2a13cc30d04f106a622681a88a03483c2d944cf8522507225cc45d2711121622793c0874713e4a21420b889e082a057c117015d0b9e22c869883ff189424241b39dae03848fe8f0682970334015814b04de15bc22d8195042a0db44f3846b001e43340498acb099e2b120cacde7222d063e7158e2f0a5d052e0668639031e065427f814a832b18e422d863d13c644f20c7c4b92281052e10a856f0c7a0db402691470912033c2af9496826b44fc8a18fcd0ad243fa066c09720e211640ff9080815b12241734097819a02b404b818f032a04d46f384890296191c12093170032010c3fb87fd0b1e20fc2e884db0aa653bc28585e90e663b2c22781b2829704d4244826f0c720e8c98b87f7100647cc017814a8747379c8644135a1c20db48bc86390a4204d48c04195819a02b404b819485cf17ac12685970a01065689e90d508b244fc26d82e721fe09cc3f6418fa28217548a0826f0c7245ec87293170fee200c8f9802f0912052e942849b0aed025e05680cd0ade116c0c7809702964ef41d1414b84de116c2b7846b01262b1426184d115862974067849a812f063c22d856f015a0334102814b1da63abc04b939b277a122476c837d2269025e244845b0ade4ef404b91351db1052e22d856f06da11ac8a38893227a12242af94970052033c15c814b15160f2c0ca418f831e14367178e2b0a5e462c240c44f2489063e0569140828b1a3c98a41199da63be46828d030a5d02b606686390522081405686970a1a04640708489268211c42a8818f028a113ca898ef31dd63acc21e824b09b63b7c12a864b0c66163c39994510849051607084591e023ae426d81451d95063e95994c5031e013e34b92b32a2653141b693190436013c5eb849b087610f42388fbb031a062499980b7255a03cc315848129821d7445d4119815a03848be8ee921c24acc98c804f1fc204648af450d815a127e34b913a815b116424f84b922f61f34348844f21ca))) (q (q (ReplayFast.packedGroup 6 0x11482c825f20410116061821b0d2e0204079836f0246061c47b814a8063002c01880fd286a48cc3fe883f26fe011476d8ed31dae3b540c1c67f1b7d01160189233001601140c186871b7e3baa0c1cf030c623c22022c031024e50d43fe882d01fa4cb4a23883f26fe07b40228eb4806307cc10780312a1a3b5a018c0311d2e004c3438dbf00ba3bac77986c1077e3a142778ede80633a5c22e844d0d0e11a42a88dbf00a613c40e485e919f633fc75992231dd63b0c9dc94470b2e173409793250ffa132c5058031105a11fc0c1420f841e3b4c08a93a30912071c3fe8ed707763b52107c1f304de0116343804528c21ff441f820f1dee158408a8489038e13249b685131dfe3b9478587330efa15b43f2420f834e083c7748561022a122405392d309923a142c793671dbd09be7748eb304bf1224a2341f380163bc20f6c00b1db6002c77d8f090ac204549d184890ffa4b4ca23883f0b1e3aec053943f041e3a3c9b38ee68377109c4278fe8832b002c781414ba4720162098c0c51d1d0476343820d08ba474470891ed007200dc069843520310466226823c82031a1c10d9393037643ba040c02900fa014c10d869723ca43bc04081ed04be0f1a066c7fd0986132c9fe40a7822a1584062864d0916029c3fe882d107e06140be811d26da144c18e8385025a48a204bd2032925002e04b80cd0c3e002c06680972119033608081f31bce03347df4101819a002c08c81310202052a098c0fd021a3e5208cc1010296040431c800b00ba0a2409880cd0232044c08691331f7a3f3c13b924b0ae6159c11791470cb2174c7e8414b8262033408c800b08b201543fb880300c60194000812f02423f447e78fd30d1636fa098c05d00160334098826f091213fc24d86390aed04c606684ff093612240808639001601742bb4101801609cc87f40cd819a04042968de7204d0406066805d0202379c13781190016025c029807d026252ac9c581950052052c2788ce3121609dc7ee85672a6a058404e8315063200dc0d283970819052e06681010295065631c82891d8a09dc2b985670f063b3c2e98ec6826301f431c805d0512379c137844f0262052c278890b047a3a6c9b88fdd0a3e116c23e840902c1052e6f3911282633b040898a68820303342b084890202379c9d181150fee1ff4401883f16823f6409184d92522409a066c1190016025c02e814b00520b3c1778131089e06543b1838b02b6033412b82e906b6008467784c5075a0d446b98df4819b0b9c91980cc832b1164880903304e6049c0ca9434826337dc02e807d1c4e0bf46ff857f02610bf622784f1121609dc3b18fdd0ae6159c8a392d508363af40554131a20204c486b42ef801644cca5b90fe859f12242b0814b0232002c16782fd022a150c96982ef206e163c195913285fb0b3c27f814b001637dc08c82fd0afe2e3c97c42fd80160464244913305df4e8ca8e94b70ffa440c41f88ad05de451a167c2cf09121584005854305cf406c0989022859f0b3ca5584890ac2046400584590c724e8c08a951d0fee1ff4401882d107e3f6428984d925223f740668123115a01940c091470f0a172c3d587950d162ef2167c119091215840059133022e4e8c96987fd0b1e20fc28982ef0e66451c34783ee8297002c768411982320f5c6f3814b1f8a07ce167864c82970f5c0a5852d1bce04640f9902b1bce13c4485822d02462d0440287f900ae08bc1228ecb1bd215f20f9c3d7029614b408c904d1216048c5a088050ff21e2402b414b82320f5c0a581f31fe20dc402a82cf82421fdc00093ba83e7052c08c83d71bce0b3c7e2414b82320f5c0a58de72241052e08c83d70ac21224080814b1bce40aa0a5c1f30296046404b805d00fa0b9c8b282e908424be4a558d2b1c4e13dc27c838127162e3c92d86c901961ba418d834f29d217241d442e787ae09bc005863900ba0d7c08b828904ba09145b342cd8ada10620f9c05d0c72002c1eb826f01e1052e08c85db07ad04661eb866b0bd609bc22c811909fe16f42c082490fd607cc3c5814b0ffe165416689010ca6517438b85f1116504661eb863900ba148408c83d70cd617ac22c824902960b3c8fd8d5d0a5d04661eb863900ba14841eb85eb08b2158424482fd023219ac2f584591bce09240a591fb1ae214ba08cc3d70232002c1fa8415084213641738c94882b09bc31c805d01e10fd61eb826f001618e402e828904ba09145544119801604641eb800b00ba09bc31c8289022a29a2087c10f091e0b1a1ebc3d70016450a1ebc00b168643fa1ddc83f26da02b48a342cfa7c21fdc3fd8803101e29448f942c989160444163c0c510190b0e06292372021094e08690d5228644fc12993b883b3116ca2c414b91924f92080c12702024d645a040f1851224bc078413988b617d2066d0d90262440a056c6931ff5002e05681d90296002c0668ec91d162d0c925810d091e3c1c2d492d30d221122056c1d9029602b400580cd0d2e04e46df82c716863a349aa82c2858f3a043608ec684a704bc1dd87fc83b3052c00581d91a223b249258b43045e16a47838691059107660a580ad0016033404b805d0d2e0f5c6df8ec316863c04a5b923322ca13bc74f4195a71e1fda0a5c14b019a002c05681d90ac206549d187f710060b0c129869107ae0f1474542c38016) (ReplayFast.packedGroup 6 0x784a458bc68043076c030802f05220974010802d08ba017405b8433086a11343f4917b042a05ac7ee92912a6a4aea05bc1db005a00bc07380b725da115c8bc40b78cfe0184017829104ba08d422e81db00ba00c44f980b702b609f420c82eb024e2f22073d17b005e08d40ed802d00ba00c40fb80b702c208aa030c02f01ce01840ed8159053e0a4c08a856105220a141198eca853f04542b0829104920a14149c561020e3a5a142c07d0b3a299c091825b0c0e052a0acc06101ce05642698f0083471584083415980c200bc08a824900b2071c2b084ff14e615ec341828514ed039e030802f02b2068c33f856108ba31d424480812746041c399951d209a182c3ff9049049249ac32980e720a1068e2b0810720950566030811503b600a42b084ff005e0a4402e807d2716389c0d1867f02b213dc2ce84211fba048c0a7829f125e275495d80c30295056601781db00c201749c581a30cfe045427f8291053e0564497825b00b22ddc0e3828598ea020430591848347045427f8291034613dc210892f0397096c53341a3891254748c14159842a163421092f91c321b8c2d385e6820f12242a140e791be1df42b6898280c3039c774802f00ba076c0538107089a47b4030410780ba076c0538e4f00ba056c06e8e9e80c316f43ff87ef0fee092474e806126ea3b22073c10722fa01740ed80a701ce060c0ac904c81cf01740ed80a7089a11740178291034613ac2b380e68347418c0acd2332309041e017810702b216f43fb87ff0fde0924823806126ea444a0b5d1792466411a0acc10703b600bc148805d00fa4e2c713815909ee16742108fdd029e45ec33f829f24a60c6c4ea84130b7e35240d189070bc105668bc845725da444a083c45d03b600bc148805d089a029c0838551148e07dc27580e783960e2c0738327092a1d44129878102b2151c3538a1f061a20f44a986c482b31d4401482912502497c0ac830d062a01ec06586c5050a0274174816b04420a4a0fbc44d0aa2291c2ad9182820f00bc14881db00ba029c226845d05de13ac2b381cb0716039c19384950ea2094c3c082fd0a8e07dc3538a1f107a041a17ec45d089a029c014815905fa01ec065892f05d202720fbc49509d600a42a3898f108607dc36242fd8ea200a49408159061a01ec06586c5013a26e4174816a85df00bc12481db005200bc05b805d014e0bbc226845d05fa19fc4f980fd05d701740ad905107ce19bc18e8b3d17aa2f8413184bd05d64a745f342fd85de03f40ed805d014e412a0b0c0fd03b601740b0815b151e2a342b98501097a2a52177c02f049200bc14881db00ba029c17e822b0ace0cd2115c1db00521174017805d02b60bbc05bc4a7016e08aa17ec2fd0ace29ca17ec1db05d200bc02e80a7005211740ad84c505df0bbc33f89f305fa049c5a88b55097e19bc414918885fb01740ad82fd063b04bc82442fd96a212fc0a542ef80ba056c0ed910d16a62d442b98501097a2d5a0b0c12f20b5029e22e84f1295e00c40b080a685cf211c15442cf8e7631d2160c419056709741228aae81cf13ac0734273838e524a12fd411084e4bb212ac44d039644e41c542538ace13ac521948684370f7c40d41db805e076c10d82551fce126c12f8fe1002e158463a926b010219fc30582531fd5097e7f084892a3a3f8a12ac49b1ffa3fbc2b08c75091249ac040951d2002182c7fb868304a715b4651421b818a00bc086864d02421b043ff87f70ffa001400087ef100620b4a1c821b04a6083c8c9425384924b94129843500be4472129c8df2239086e8c2824925ca4452107c8df086a017e341856d0efa235c02f83c083b7393c0ed41ed84664b920edc45d005e076c4f9820f03da3f8a107c6c1230a44548c4824900ae099435141db805e076c7fb81ed88ae3efc9768fe683b71b048c141618ace21ea018c44d08ba014c278807d1216338c7ee81db02c20d4ca9a83190d8a00c405095150ae624e20c3c251058104762778118814f159c226845d00a6029a080c00b1df503de08e810081071cec39a83fa805f00bc0419142814f0ca40184083805e002c041844d1dde01148e691ac810700bc8c58eef0d2e086c238804d0aa2030c8be81152746122404087fd038e163c416883f230a179c0c28513015a0ddc8c987ab15f1011622691ed085d00c627880530d8a4eb2017c031005e0114041923322821134005913f0ace291c8a24083805e4504018802f008a020c05380130cfe451c6df805d206244fc36083bf1f9a13bc89940a7805e002c8a24083806200bc022805d0016451433f8dbf21aa40c412994470a2e3f32022c04501fa50d43fe883f26fe44f2040c11504a9011602281a7206244f42b093a30912071c05387fd227e3f3441f84f7084203da022d13d04be4352017c031001600bc22691cd085e4632017c031001600bc07e8127286a1ff4416883f265a4dfc969917f0d0e11c42a8817d01860134106821b1dc500be0188205005e117434391cd086a011404081a7041a4a34026917b007200dc053901901a63f92040d0e5104a511a022d1cd086e1a1c9d791e504362f5c02680c3008a00ac946811d016a005c199878705664cc2022c101002e511c2b590e0805f002c8c6805d0016011431e928d230e45fc0178082808b1a5c2388551043601347dd8bd7275e)) (q (ReplayFast.packedGroup 6 0xfc065812d017e45c41b183df00b21ff4416818502f61544051812308b60a3a096c44d09e2338c2a78fdd11560e2a01fc00d0042002c01f8769016e3fca078c55b230d0196005836b0296016409787fd1ff245844168322807f003401780651c9e156c1488441007e4582032ce4f001a0084017800b00ba12cc032812f1ff245848d483df1a6648dc127406585222a3c2b9827d077100360068021001645fc2b08021001a0194005917f020e413a05dc1150295019605d800d004200bc0328d2b0522017412d892f01e2299c08a852680cb02eca55807d00a60034010802f0522002c02e812d285e437c146806504ea16740a78df301be0fcc14d82e5068205dc0168efb037604e4301858b0b06073a0ddc467022a195a0bbc29104b624bc0788aaf05322a6a032c05d004200bc148812d285e437c14680bb001a002ca9a806525f2120c0bb82650a4e5474895417780162a0c0b0c12f1e050196148805d04b624bc0788065150104b605d80cb00fa389c014805d2716014c0068021025a2e3c0b084f71fba494c18d82a100910586241800b22fe0566a8e9186825b02ec014807d001a0084017829125f202940968275072e0e644978a67052224bc02e80f115622aec2848526825b02ec00680210016017405184e509b2045c08a8081091231d464586112321045e005917e81bb126c2478b26817f09248d140bb8042002c7f4800b004200341b780b7893615a2051c55b0ac2466a032c265025e44aa019c00b1fe6400c7fc824904e50036010802f00ba0034727815b014602dc6eb83d90016039c1af8e3714c62a6403286f501ba092482f906b1502115c3bb866f0ee60e741d0839325da4f949c88a85152e2a1c32982690db20d241568bf710ca07d40199324816f0174010800d1c9e002c073815b089a1d6c2b9851f087615cc5478a6313e6156c07e905a81470034010802f001601740ad80e701460f9c53180dd02ee41ac2b98a8e8147056c544406581fa419a006c00d089a00bc148805d19c6242c05b8065072a497c1c5862880cb0034a558ce300a61134010802f052201942b381390716180c2c5839b0b0654644978a67156a05dc5574065804200bc148805d001a0a242788fdd016e242c226800b09de153ca9a8629125e096c05f8ebd00ca028c1f38173226209945b340a3984613046144065852201741448b2f165a0f9c246400d8042002c7f4800d0042002c0ac800b0042003408680c500ca0f6401781170b7a1ffc3fd87fd0fde203c416817b2872049c0e3400d80ca1134010802f0522002c27880b7107a4a7485080a3001a03147f440a3816e13c422680ba801b20f427884ff06be01746eb85c901ea1dbc1a78393072a0e4420d8337001a24bc59a8b2b166e2ce4366812d040d0196010802f0016019480180a302b312a483340a3a006043405b8a6d07ce46ba032c0210016028c0ac8fe9005e0f9c010800b018a04340b082490c9a1ffc3fb87fb0fde200c40781c7024e06ec93e932700ca10ac241829d274d071e124800b20d61d6c8d98483012200149ba902c82c3002c01086c10952417a0acc02100163fa40518021005e002c062810d022e116c32687fd105a0476a1c817b024e41ac4f99064822f0434073817b10561fe42de40e7824e04bc82f40a3889a0084017800b09e23fa405183e7016e1b048d580bb88b6159c14540b7889a18ea051c10d14d9018608b8561018a122c10d403f87be02da011c48909d900860108061005e0a440738023007e3b7420c403f889a047413e803f04fa11342a882451e2201643fe882d030a132c26a84bf15c62bac5038ae48047039c21a84330042018422e81db005e0a4401481590832008c341877d0ada4b2c4ef88cd0cb602ec50f948f1326028a0acc02f00c20084073811d04fa02da08ec44d08661a0c3be856d25962a2c3f380bf2561039e0108061005e0a4446f827d058102de14882b2807f2b9c2b285611df900c684c8a6c80430084017829100c209842678031230a01840ed802f00ba047401f80b702b60562018c02f0522018413084cf02c200c48b091790ac2039a018c55b025e09cc018915e82c300bc148806104c2133c22e81db00ba113405b815b02b245841ef811300b21ff441691830cfe27cc52384190aa2309c1e1866f20c10566148855b025e2f3c2b9827d081d02de226845d0479008601080b6823b0914139403fa2ca091401f40b780c245940178291048a097405b803f230a44640e394ec816f00bc030916507be11740ed829100ba04740ad80b713e610642e38bc8816f00bc03080b6807f46642ad812f0063102c91b80568043018401781590042524c0e38160804300bc030802103b600b40ac829100ba0974488803f1dd200c40ad8a81025e3baa0acc2911eb90086030802f004205641229493038e44520b5d493038e45820acc16b1c4205ac16b802103b600b4030802f0522017419e8159042a09747a8416b8042444c0178061048a11740ed829100ba00c40ad815913e609f420c825d1792049c813415980c2412c8c184f322150086030802f004205640b0c2cf22c10566132812f08ae136c03292bd1009039e14883df0e76045c5b68b7b07fe2dca05bc05d02b60a44009827d083244345e4402180c200bc148825d04ca08d402e802105b20b5418683090616) (q (ReplayFast.packedGroup 6 0x450488b826519e50086006845d13c60384030867f042a47b4708913b08e2024c010818d05350186006845d13c603848a08fe522f6445c12f93f30abe460c76e918e806f115c0324021826a44f2008c0cf005a032417483751bd602844108015171e1ba42a683f7079e16ba006c00d001642b48e78011001a42040068021214a42ac84682b70bda059c97687ff0fee115c25187ef1006429c95f9375215e000c10740118022113c8e64011806e00340088eab00423aa424494471d45004622e9513001a42ac01b80610522081400880f7001a008430d907112463ea2030c00d0042429201bc06108ba003401b9513215500de106802b034e003414882050d0e0084302801123da03dc8f291e31c223eec21b849b0c3600dc05a90d3030e4284199876917362e345d28b61174e1b4c3d881fc80cb136c2a9848902360fc4639860926b50086005800d215a0084030c00d1d4d00fe02984f1039100860108011008a060c006900f211a42040b387f71006099498890a68043003402984f108ba11340e485f9002201140c180212156420425890a6804300348464011a15200360088021001a076401940118022008400582ab230d00c622e844f0cf217e429c853f03921dfc25c401f889e47b2008c02103e600840058011003e116c08b848902b1007e0088021001a007c018803f001a113c27b835f05f100fe0058053089e04e42f484f7007e4e8c08a87fd2a2622b44169145232a4a44091839e807f39447299171224615fc13a90f3068608dc0cd91d300ad00c60088021001600c408a917e80630084005917f091200be0999186803f0044010800b0936007c1af8769016e3fcc2448a6e803f00840058fe9001a0084008802f09ee181400580c506de123c090864d00e2001400087ff0fee1fec3fe87ef10062254416883f2a2622b40188561282205f40c2851309be048c00f80f909ae4d8c2524031a29e07b4891402f801600bc7f984d31ff100be005836f007d00460108053001a0174278802f06be00c4030807d121600a47ee845b025a18a4a9a8315017a027498281a500220d62030c00b08b6044c7f4803f8016123c1639186806300bc1af84f1001a11440108053039217a411e80310ace4ef4019c00b231900c600591870016115ca89810f1f8e3f5c11d8ca0805f13c40108053001a002c02e802f087a00c403e8ce3121600a47ee845b0a9e54d418a80bd013a06948b38397223d00c6005845b230e002c3608fe8805f13c4006845100a601740e485fb005e338c054932127161254291920d0632094c2a7402f80420034005802f0ace09dc9de9176805f0034010800b230e13c42288053039217a400584572a261b047eb8fc704ca08cc4724021a39e00360068021005e0a440198061048a019484c8101007e158413983df14e60654166803080cb00bc010800d006600fc089824500b21ff44168e4f005e0f7c03080330042002c073806519ed0186019802100163c340178021001a00cc030803f07be002c1b1824500b21ff441680a30136158477d409b86c601643fe882d0ffe21bc67b812301363bea051c00b0146058467b40619c9e00bc010800d006600fc08983df048a002c02c87fd105a0184032c55b1e0501860898cf7030a048c4858130807f002c7734033801a0084017800b006600fc03080652346419c2b085b710560f0a032c02f001600840068033007e0914030909900b21ff4416812f00160f0c167905880c345c40d19044807f00cc0068021005e002c01f845b048a01848c8811307be116c03284d1022601643fe882d0ffe225c1ef845b00160f0c0c09065024627cca43906b0ee21eda032c0590ffa20b4005811c80c3002c8229165024e03f4a0187fd22ee20b44f9827d208645a201fc033001a0084017800b01ce091401f83df0226289402c403fa08a48cc8b04033801a0084017800b006600fc22d84f700c2019403e824506c603748d191650ac2524c3ff87fd10de20b405789fd235e048c2b6828e81bb002c12280590ffe1ff43f7886f105a03741ef80f102460604097c56122fd03c60058d23068627e41c6873b22450376005916680cb091403291a3200645942b09493246e0c8a032c7690a4a01643ff87fd10de20b403280f10ac23fcc06280dc81e30f7c3b4832313fa3fcc091809b8e76370c9ec4065a2e23f7c2b0926b018a0fec5944061807e116c006844d047a002c0068021005e00cc01f824509ee01842b2845b00ca40144f98ffe80cb116c1b5806507be01643fe882d0ace03140bd812304aa151a032d16913e645da030c00b06d6091402c87fd105a0a4403083df1a663fa2030c5671fbe031404d403f801a0084017800b007e09141b1806100ca468c13991a880cb002c05180590ffa20b441f89fd025e466c244943e80c3002c0b59170807f00cc006805d007e00a403e890b0a9e188c04e8629017a4c0c0e8804a807f008400580f1001a0084017800b048a0dac0328059018a1ff47ef8ff9105a1042019c00d004200bc00580c3007e00cc030807d0ac213fc061824506c6052c05fc1230b3901862b084ff001a0084017800b048a524c13987fd22c220b41ef8363030900ce2b0800d004200bc1488441022a00cc5398a6d0ada09f2019c4ff001600cc164916100c246a201fc0c3001a0084017800b00ba) (ReplayFast.packedGroup 6 0x3c620fbc0011e3907d60008f8083e700047b041ed80023e3a0f0c0011e6d076e0008f7883b300047b141d580023d920e9c0011e8907460008f4c838f00047a341c580023da20e0c0011eb506ee0008f7c8367000473841ad80023dfa0d3c0011f0506960008f6a83470004798419b80023dc20ccc0011f1506560008f52832700047c34187800239ca0bec0011f1105ee0008f3282ef00047a1416b80023cea0b4c0011f19059e0008f4e82c3000473c415980023cf20a7c00119c904e60008d44826b00046a341318002350a097c0011a8104b622a866d046104ae9ae876e824f0054004809c823b121c24887f4822f01ac231827f0d0a0cb46488a011092161c16293470432171205bc249016d044e04c80250cce044c23841038eae040a089c0010cda15cc7b84099804a026404d4103887a10ec274822f0769026e0008f56813337e422693fb0ae6451c22f846d0cce51cc13189e31c9e02640c980c10056040c04d8113212241bc08b909481373f547e88fb30bd6026c12685970255045e04d88812a1d044e22693fb1c9e15cc8a3947304c6450c086870f00b61ffc3fd88c91106026ca8790d8820733848a040258002009477481131eb2040c8a68ce12295040e0008f591bfe02640c980c100563f3c06b90d7226a043408193ed211d044e0008ee9042e3d9a012cee9004a042c01a8113005618e415e80488227438433585eb262e1ffc2518d1e804b00948bd411180023dd2012c0011dd200940888f770d16000414886391e920a246cf41119dd2338486890f1262e1ffc3f782f2804b199c0128470821f113c55140258aa219b414886390216043c0128e4b1c9a469494790d106da048c060952f216a3fc41b880c50295043e333841c821700047b3410182020722083c1b30321040617080ef0a8903e62bd847081e31afc27a80ef05ee1512077c4f50e4e0722073c6c30c06080204dc5eb013502de02c91c3191102be91b839e8153136c95740a782364bd2051c44d0a31026e3348d36812300047c2408b89c24df2039c11103aa204c9bf406f84ce19ac25186530fde477415491e90b1e0662031c05100dd01761338cf280a70f9c1ef873e806f17b44768c428067014c22e80a7089a13c42fc81c8805f3c2c76b926b1ded00860849134802f04540e2400d81de042a001c2490005002e2df808a800719bc29540018006002c778802f002e00a400680210002113c9228489001a0004001800b00664634a2c91871c7238ec15c843b0aa60fb408391670976413a019c003001643a2017c003001645fc00b800d02be000c0194017802e0034000844f0006002c2449245005e046c7f4402f8006002c01740218006002c778800d0002000c005818f2319005e001800b002e008424d8ff3091e002c001914f00ba0a242938ac2804300342ba80010006002c33d918c802f000c005917f001a18fc000c0a901ce005c399800100160034001809b1e1a3bec76d84890b7a1fdc3fe883f00423c0c9cd8ea106fa4cea000c00b001a000c04d8e3702ca476c05b8e8f01e23bec68b8355023616f49f982490b2a16443fb87fb0ffa00dc401880f107e13442888091084e137427084df000201cc99180630d5209b49ca40178006002c8c8800b001a000c05180e701f20034005800301ce005c8c6866706da44ec05740e78006002c8c8800b001a000c05189e3228a114c976911a8153000c00580a9232102de00580031e1902a605b86670152000c006800b01c2039c00b8ef101f34634032914522fe1e248748489288901960678e10802f00340708003001646341b6914522fe005c7f48065232903de2478ff281cf0034070800300161134a9880e7231a393c0af9145209e461c5fc8fe881e3000c0058eda81cf002c0018ef081bb074c28540b788e202a600680a90aea15bc2bc8003001a002c051869b1de202be005800d0006028c05791910912000c006800b016e4e0487491871c224fcc0678fe8815300342bc85750152000c00580af2322000c00591452766465205bc00300162214444883f100216f42fe9146815f000c08b40a9801a000c00580a381c2464204dc0e11e19000e8e7800280bf1cb40d681c8806f046c2459489254900462f6823f0f15000e00180111dde000c008803704de19fc006845d27a100de00180111dd9008617885a08023117400680370042462c1b6867f23da01849d78471086a024c2a8866104e200448be8789020e0d949a2904c802300341028011228500de006845d00be0db433f91ed183e01849d78471086a024c2a8865f0cc209c401b85bd0ffa20fc04d80a30846165c87090e30c1a43aa051cb0f06aa19bc9d2409b97d605a42ee829a806f0034070914721aa44f401b824d0e6a4d145b8903080bf00340708ee3004245048bd82490d6d004634381c0800700447778011001a028c2b7809b049216f43ff87f709461fbc40180a91dd23b0c77685ed26ea291c95f8003086a017c77940a9801a15bc2268a471dd9028e22e809b0b7a1fdc051867f01523ba476184c71dd502a69e8800c81473b242588efe813700340708ed080cb092429540379f9a44f401b913e80c319fc89d4011801a0044010918b223238cc33f81c11c2244ec8a180cf04660d92010cc2100190046006845d01c2278c01080cf00220f4470891632096))))) (q (q (q (ReplayFast.packedGroup 6 0x46c0028f0129de32f2037c49b01ba03ac33584830032038c0e080050492045c978805b1d6e45843ff802d05d201bc76340dd81c607040028017093603740d98125822a0df40958ea681bb115407181c109b603ac33584830032049410d814f04320924978811506fa323c1158ea700fa163c06492a101ba061a095c45f0766073409e8d6e824b117c07181c1022a0df475383b3039a04f48ff803d007628040c583cd171e0c6a08bc4db08aa17ac953889b085a200443f805b0c22109207cd5211d4d038e0718ea700ce120c00280f91dd60e2477440f99dda038c753844d148e145400280131de63bac07c80eb08f63a5c11681c90c021574028845d025634043628e8481f3038c7538067090600140d98389046211340a040eb802e3b42071c235050601ac0338483000a05247768c1f171e2e2c909849b076e0ab41ab83b306fe016c3fe8eeb099a3ba2033c0170292019c1bc8eca80cf005c0a4823f04663b62017c005002e052476c8f0108f63c3a002c01703ee0dec00280ad03ee01847538017005e09f40b08e4f24d608c2017c1f700c23a9c00b802f089a019c8a38ed3022a016c3fe883f01c5019e0308ea7005e07dc779926b089a3ba2017c00500c23a9c017867f0cce07dc00b8ef300ce3b6c2f580eb0382045484240eb80ae159c0fb85eb0ffe128c30b8733070d019e00280611d4e19fc020866700a207dc22d926b0382159c275829b020203e42f480670ffe128c30b8733143e46ca017c0611d4e07dc77980570ffa20fc017811501c712249b6402f9b7e3ba2002ce4f000a3b740fb80611d4e005c0174005802e3b5c0028f0880cf16f40fb400583ee019c6878d0b03ee19ac2f580611d4e149430a80e30bae3a5c02c87ff11921fbc76484ab01e248ec8f483e707ca06740fc8005106622c4a2e40e383ee19ac2f58617030e03ac1af80611d4e038c45f8e8b0b7a04343ff87ef1d9212ac078923b27a647a41f283db2986067441a81f881d7393c0308ea70382524c3ff84a31dca07dc1238f08800b12ac1ed83e504ce17cc1198d190c8a109c02c87ff0fee1fbc8e3822923d2337c00288fb01d6049442b40f9860a0c4418a82b105e9005e0a48eef1dda005c77581170d2e11c42a880e11d4e3ba408a84db080e045c0708ea701f23ba408a8489226a3b7c7a58eb281f3045c34b801701c203e208bcc17046a039e22691f0802f039c761823f002e0a3c0308ea700ae1ffc3fe84a3107e061c34b8dbf04620454a2981610ada12240408561226a1324289860b188a0864128822a81cf039c00bc687046a36fc761845f0d0e09fc50081531d2e09fc0b880611d4e33f47748017022e1384779908b11462004a4f40e78292014422f80e700c23a9c76181c1182e07dc778811503fa3fec77941fd8e6a19a414f41f782923bba073cdc71b7e159c34380e68293052477641d79d9e092c76340a988aa02a204bc115012e143a0e4c05108be07220cac5f9094105266708234828347b40c340f5892613b2078c23304ce03c2036c16f038d0186240806d032a026c030806d0349018603681fd273615bc0a4806103ae0db40b48275092613fc24d855f174501860fe939b029201b407a80ad00c207dc0f68493000503d631c836d0ade13dc22d814101ea152a0fec14900da07f4102826509120954030836d04da0a6400c800304be019413941fd80da07f4100824902920424270848900b644d43fe883f0a221cec11a81d9034a12bc0b5420180da0a320fec06d03fa0a32053c4d1014d07f60a4806d040207f489d806106da199c0fb82770bd61cd408482490ce908060a4848b00ea041412483e100b613443fd80a7901e029a0ebc14900da042408d8205273609d207ad36301e9065603691fd093e0384048414980da393c0888e4f029103c61b982e681cf113422d84eb020203c4073897904a60c443c2414980da009403081da80db05542b7819500da0524231846f08662a2c2a392b102ad065698493150d263bb209ac3371896075a036c06d086615c4237406d8ade0524036913a8263451c09885e90bf207b40ca82890466099c2e6817704ae2aa2098c483026205dc12087330ec604d2098c483052e113c12b81310c6a447c399813598ea0802098c483026204d42c7946325a6043408a8277092a080214bc44f0e9e09040bb8257032a18d411982968483113c12080430b1e18b4345817c83ff117c0cd40a388be01440ff80a2855b100c2cf82ad0af2065a156c40308be167c17290cf032e02840939213241645d4a5f429f847e52720abc78502ae0a7a00bc017117e16c2155c23302cd0aa62a9845f08b6071200ec3d500390a86231832e853f0f5450041c1804a3bea0acc1c1003205620d3c55b0aca069a0e9c249047e074a095c10d018a015409087fd00e220b4095429d862e49fa14dc051063d00060008c12853300047964293800239d2147c0011ced0a360008f6c851700047af428580023cd213ec0011cd109de0008f1e84eb000478d427380023c4a137c0011edd09b60008f2a84d30004791426580023992130c0011e49097e0008f2084ab0004793424f800234ea126c0011e2908ee0008d2c846b00047364231800239ba115c0011cd5086e0008ce684330004733420f80023ce2103c0011e5d08160008f28840300047bd41fd8002) (ReplayFast.packedGroup 6 0x17c03181e703d6078c005805d006e173c0d1831500c215d45ec406383ce07ac0f1800b00ba011401b8039061e0c542418a1f00c61a2c34985cf034601844f185750ca24744137806103fe019c037c5590eea32fc25e8cc480cf05640d6406383ce07ac0f1800b00ba00dc02fd2e7034500de0f18165006d017601281da806f0c3c1858317062a0ebc25b402f861e0c0c1858317062a087c02640178006004602281a4801b154415493bc8007000c11a4005a9f607a423940038006001403e806f001a52b405282d300210036017801700060014680800d1d4e04540338149006d0046002806f08be000c680801102a205340178017001a3a9c08a807d00ce01440a49251007a11cc0f48037805a072a008c07d00d22804a74800900760b541e694ad00c5003622f812b23fe04f40c583b6800b3404017800511ea0df40338017029200347638ebf1d963a4c00880371d4e154c0a48ecb005e019c02e8ecf0e6a2dc202ec57914e500de93585570252500c1c485b702961fdc45391c711360bec33184b50a6500460a4800d1d960014763802f11ea019c39d80111d4e155c04b4011801a00bc1be81491d960d7c02f8ecd002e097467a80051d8e000c008806705060edc03585b5060a00dc02e8ecf0ed6075c2c281351d5a163c66b405d82923b2c02f8ecd002e09740028ec7005e019c34185790aa6311201bc00301a2052476580171d7e019c037866f1d923b3c384857908c10036017837d00ce117c0028017029200dc12e800d1db23c0474f9165068a01741de8f0d1e1e1a0c2188aac801b00dc017837d00ce016c3ff87f70fde471c76f800d1d2d017e0178067022e016a01bc02f06fa000c22f806f002e00dc0a0805f005a0ba405280a1002a0b6406894fb00d211cc1db8a2f0a16048c2c781f71de2098c22a802f000a23d41be8067002e4dbc6478e9480bf019c00b8149039500de017837d1d4e3a5c01b8005002e3b540178da329d900de7538e97005e001447a837d00ce005c0a48557025200dc12d80eb29da025c3ff87f70ffa1ccc3f791c7105a03a40c0834307b20eaa01bcea71d2e00bc1be800300de005c0a4802d05d200dc76c805f0fee527a02fc02f1d4e155c74b800300de471c8038071013e030c8b940378aae53b43fb87fd238e20b40d540038022019c002814900063c0477c8ecb1d1a136c9528c730fee15442aa838f08e23c3c3418f0c8007000c017c0111dd1000e7428067254a1ff441f811b09263bb4017836d000626447794003800a005c76a80031e0900be7428067254a1ff441f80051d4e34a47754011802e021c008802f006e3a0c03c866f00bd01e60178087006e3a042f68ce9000a3a2467580171d06004427f806701f216542c88e8b0cfe4e0c75380570f161fdc8e3808d1cf6175c23d907701fe0bec03c8346811b00bc0338087006e3a042f6878b0e661134037951480bf004c7484037805e005c02f8ebf00de00dc06e8ecf0cde548475380051d8e1134033845f08f6015c74987ff007e4be425185e91a3e3ab202fc0372a42017c03780dd005e004422f80eb0a76023474b8ea7000a038c775408d889a01bc01f93ad2a2a242c97c85ff0a7a33c41d1939880bf01bc169830d05fe037c0504037802201bc0a4805f006e3a9a02fc45f00a211340378e9b00be004403385d71d2e01643fb87fd238e20b4046801302ca005c0a4825d00ce00141908419183203641a28ec71a9a3b3a06cd16924824582046c005002e3b5475f8dd3226500de035845f0a0e1134028857527060a0c28e804105761d9c35586eb07c500be0a48f0702923b2c0028f01002e3b64008806700de19fc9c18ea700ae1ffc3f780371d3e03fc01780dd22c900de0a480871d1a3b2c226806708be01bc08c803f19c64be42f48343290a3ae2008c087089a019c22f806f000a005c0a480111db23c047658f0d1d1a099c2f980570b9a1fdc75c8e47005a049474f40119de2036400895211d4e00dc33580f8806f0234043806708be01bc00280171daa3a0c22a80f1006e185427388b91d2a20e408c8ce325f20d0c6ec8eae81e3021c00b8e83000a3b54226806708be014403781490cd2451c06e85730ab6097474d805f226630741a28e94802303640468087089a117c0378005002e165c0088ed51d063abc01681251d2a391ca4040118b2a165c06c808d09fe019c33595211d4e03c4255805700220c941ef83e70ffe1fbc8f493d3033a539c47881f8811b021c226806708be01bc00280171d8e3afc74084550cd603e42cb8ead005a049474984e71c8e35543fb87332806023475340f980ce352a06cc5eb1de9021e0a0808701f2019ca2a8e96810f051c753810d010e03640628a58828300147754125a42208f208bc005002e1ffc3fb84a311363b54123916081c7005c768847b1de503762b9941e80df03ac06e8ea702923bbc0718ef10bd600147758455049219ac11a845f19fe33ec03784830b7a0d543ff87f70b2a164432988c9018e216c77684e313e6223477988b50eea17c4321826b28b5037611a952100df038c0e080eb090600140a4806f1e1a3c0c12483891d4e03741f5805a81bb0a3c0e0801702360df40958e8e80df038c0e08017029201bc14980dd024a00140a4806f1e02038c0e08483026503760a4806f01c607047468e0f0292)) (q (ReplayFast.packedGroup 6 0x232c1b0405d800200f40ef8472803b002c0008369003a2802028c3190626057201bc0010bfe00da022c0450bc5013e007825a808b53ec3f1403b8002002c22f856709d6040201cd521000100de27e81c880670c1499e402f800200ec0a68068803f47c4000401981ce000200bc00100c2126c001928f281e048c40a801700aa0334537401780020184001940f251e085c30d900f002e00647d2853107c215442af84711f5a1a4c7d840198002048c0b6881d00ea029c40c401780c21494012800d216d004e43e8000802305544bc400f8002085c001400d801a003c00181a90001003e0008465089a278c8f690ba801b003485891970002000ca39809323d900360008061001a42d40018217211e092400788150c36126c5b790b321a2096a007c00100c236b46d780c0801b000c000867927d601840878031251d002e02880018002069400f80010016042c244800d0346003c456951d0389003e0068001001606940cd800f013653d48f79512801f002c085800d034601b4137400d834a0004005800304de08ec030804f031e0db40e2809b02d6066c09681c6801700040d2868b001615cc08182128017005c04d800b034609bc0cd866d00bd002e00081a50aea19ea000c001006e000c0d28045013500061488037001a000c000857502be033c00c92fb049e003c01793131076049c4184001806e00e4000800d0066004c008867f0016018c032805d035a19bc8c44065850a19bc1074063840a19bc14c401182f606ec0be847b04a9002e0e2800d0066056c13081a3025203f45aa40018072000c01b806300ca019c000819903c207d40f680110cde01c2000c06700ca018c1488001022601c40058285040a05a423d81ac8017018c0328067052200040898071089a0034037800b00e649b403b821d1542247c9d7822280ef00a4a849505024e012a039c137042a11b422981c502d64e14273826080e3003448586230a9e18a423e8aa10196125a037c17b02fa0f9c25581d080cf018c238406591aa018e033844d0cce018c2b98693012206ec0c985bd0bd611543fb878b10b61ccc26c851e80c7199c0d1819b04de017e1f384ab038d00e672780378002042a017c00d0aea4bec0678191079238140308029035e27bc0b1827924a601ec0648225020e06dc2819279004d003e006857525f6033c0c883c91c0a0184014844d0a3a54c49f389ef02c610ec2238279063201ec05e82b503424c4a000c001001e0384146400f80020a34017800d0912000c0d1820d0ac2003c0e38d8d09920762017c4890346045489a816a80030004146802f0006068c0e9803902d6026c244800d019e00a427f8597270244d4443811f006e128c6f5807d1296479c90f92c5027e04ec5c78db918964aec0cb93e90af245a2017c0010346003400180650349000608a806f00b6017c3fe883f022a02440b284ff001a15842448fd9010250fc017800309b2000421081d480bf017c12e811500b61ff441f8561010231d4a81828d0c160cfc04186931889017e08a805b0ffa20fc02f937f04c1017e001828d022a13fc006848926fa44d426c842102d500460f6847b04d9003603b81a500be0184043800d0cfe1a5c349868b03320a2c142816902de059a006c08700be0034456828c801b000c02f800d0022021c1464011842a00ac22d844f277a1694a8d85e124da073c222819f105e0654316400d80be093404380610022083c0b48139025e05dc00682dd2a3e504463a85990b261002008c087051a017c043801100c6158c126845b2a2601cc1e28269018a048411780bb00e202fa031c45b00c20a14a89820680230044031824d023601e2043c087033602b402f4087810e093408d849326a5021e008806280bf093402f80778022042a037c1d305560a2a008c01100ee068c0d2826f0aea1c44226846b06da393c9f3925924f64c7ca7981c506da15d4037819a80ef0044a868c2102f5019e12482aa802309340018e4f089a004422e80670bf200fc0e280fb04c1019e146810d018a11348e6801303a6016c3fe882d013650e40cd40119c9e004403b80c5021a13fc043805500ce04843fe81a700ea20b40c2943906420a64098835c80ef13fc0088e4f034a021c03b8573118d01de247810d00aa1fec40780c5012a220c47386db024201dc16887fd105a50e43fb816903da069c8c48139016e1644063832329fd021e04c81f280f30b0c9f04067889a15cc347810308d1002e00583030412019c34585e10bca168c49a89f30ae6040a033c09b051a082401c800b060616f43ff84a300ce0d54a23858f02d617842f1802b033e1a4c866406784920594211848f23ba093413781830066004c0e2826100bb11ec0cd403980ba068c00cc01700ce15d401c89e3049a069404d845d091e19ec8e8826f051a00640b540678aea018401c830f062a033c418819103ba104c0b1405d80ba00e4031841303ba20c40d140638216068c030824d00bf4fcc0e2405d8216122401b8133038a01840d1403782120982017c17b04aa0444294808a8017069400581e303d653d434b802f190a0b12005c05d006e00e40f181e703d6002c0d18061250a01345eb91d100be1a2c244806700c61e2404d406780ce07d2031d3f90499017e27f8471275e06340c480f30872026a02ec03703ce07ac0f1800b00ba) (ReplayFast.packedGroup 6 0x440208ab708ce2ad422787b30f5a0112020c011089e010455787b10f56011655c814b1575010601080650f1a00e6077803700330ce4026400180ca0004033878101fa047c32a854100e5004601c8011006a019407d80d9089a00248f6800f02520c5c02681512671004622680190022038201fc1e507064ce2008c5730ace00d403280fb00d20364226801100de0344327803e807700a40254011806a011433c804108a20184032868f01b201a407d80110076008403784f1007e00bc036810302a604a418b804d0a46036a037c27b0066000c026802b1bc501b6032835d023201ba008c065008a1c0429e8141002211d405140618d160116228801e8087039c06c81530e2500de08980968047044c03d4021807200360308065001a113c0a2801d006a039c034810902460084011918d230612242a9904b231e4e849b480a8804700948cf400d801a008c726806123320024032803501b2009407d80690212098c8d1812320ae01ac09784e7018e448493e8cf3014a3fc2011c00d0012019401b858f006a01a471a802302620304067836d009a126c06a8189025e031c027804502f21412011c0350212003403080c7008641749fc8022808712241f08553234d00de24480c70085008e0678f9c8043113c2fc8679006e032a006c06d004600d4084800d0912018403a80cd0042020a03ac06d004600d4084800d091201d489a80cf026501b630280c7005602e401a80d9001a12240364023801a12240118035005602e406c824900db033c24d804900ca01a4036810901f6002402e8c6d01e21ae437d8085012a30b425e8c368047003401180bb00eb01d4032803500d200342a98489001243946e580cf093603040268189174503060a6813d01b902ee006802309124e04442883f2a0601d605d80cf0529008e03080750b2e008c1218737019e3f0a03ac06100ea407c05dc035021101d6244806100ca00d4034812301763edc08292c9103a01d428d8818817701846e780b780120302006c065006a01a40918109004a18140b280cf016e03dc1fe80e9001a139c063927c816f033c032803500d201b406c8009016e02ec098917a8177019401a80690246042401280d902ca055487980bb09da448a0aac2630c0a003406381552702221c6d8926f20510556937901c816f00947f98d65016e03cc7e080b909da3ed2067c029019e000a074c065006a01a403680d904c6009400480f71aca03cc7e080b90bda17347da40a581d24592004c0410012113407e804100124b9c18680650ace00d4a57812c80132e2c02082d300ca02940aa8deb0142002430c806882ab2e2c4368a6f006a0294084829481132b4c0448a60814b0c3416c82d3171602941848065006a01a40aa822d002e05720aac041275d029601480a4826b04a4024411181a6053c02540c7a446031c124823f02620232063d2230262031c119912c817300ac06a8002800b00d4069800481670c1405c80b30222012c0da8134825700bc035831a80df019401a80fb01b213c409581030252019401a806900de4ce4026415386060c0404d4131805604c402440d980ca00d406c4151806a00a403480d9008f01243588003808e000a024c0490005012e0258002809b013400140d581aa000a069c0d30005053e1088002829b0874001413d8412000a098c2150005033e0678002805300a4001402b8056000a01ac035000503a6183813c808b011406c40cb8196492200ac07d00290006000813080cf019c07440638df6018a01dc44d0075052e3dc88f880630184018414980ce1512023c035008d012601a804881c7000c13180e2809700d402540ef879601ee19b8096802b005403d812c800303bc00040e98a6e14fc0748072828f3cfca608072828719e424240c18182000a081c0650206003a0a0c4eb069500060ab8000801f003c1b08000827f0724000413d855a000209dc7590001002e00582a10001028e051800081df002c077410f821e000209cc4ad000100c60078030826f003c8a041358016003c1f44133801e16e2098c00b07b904be1db8000825b105c000412b87a60002047c00b011d03b600780ec8253003c5174125801e20f2090c00b057d047e00582b0822f003c379411385be0002088c00b055d043600582a2816b002c05a410b801e2502084c1cd0001041e00582268207082c0004101801e44ca07fc00f228d03f6551800081af003c06b40fba9f6000207cc15500010306060800081e70a0400040f1a5c20002075c2cb000103a600581fa81cf338400040e3a8e60002070d3fb0001037e00581ee80d701ac00040dd8a92000206cd20b00010346007869a819b003c81a403d807a0002065c46500010326007914c818f003c8ac40c5801e4252061c00f22a902fe0079092817b003c88040bb801e453a05bc00f1f9d029e007908e813f003c7d2409b801e0a1a04cc00f0831025e007841a812b002c0df4093801e0972048c00f04b1023600791048117003c83e4087801e088201ac0350001020e00790d88103003c86b4079801e435203bc00f20dd009e005802680e72804000406980d20002038c473000101be09e800080db050c000406788c60002032c45f00010046000801109590116000800f29f628bc022405f8002003c02f406386820ec2002c0010016117c002405f887e))) (q (q (ReplayFast.packedGroup 6 0x4406b406f80ca03ea036c00901e501ae0088e2480d3004424d4005800a0602033c0111c99018e0028ae680c30014557405f8002430a02ec0110191015e008919880a7004405e404b802242d2024c011014d011600080112171010e008876c807f0044876403d80023ec201dc0111fe100e6002817e806f0004860402d8022420a013c0012111006e00282a6802b000483d400f80220202006c01120e5001e0328068800b0034003801b000a0f64007801507be04da00ac01b003e001408080070036019401a802901b200340b2802d0d06024c01b8015004d00de008852501d60914533402d802200240328007000a0f6400d80e502a1003e0088693016e039c0724005805a006c00380050d2602dc07386ff11210016003802d003600340b2800501b2002403282e5006e003c01d805d010d003e032803500d203ec06c810704f6079476e800e800b00440028065006a01a407d800700520364016801b001200340b283d91042034c01b827b115a013c1d24037805200d41c1829d006d0016003802900ca1aac176803900fa00bc002809c8073001c176801b0eaa1ab4032803500d200a4016800d02ca0f6409d83a7009e02cc456812c806f00d407d8036805b001c00d800d02ca00b201bc12b004900c60088065006a01a418b8b8f0062003a016c01100ca00d403480fb01b200b4004804700922e3c0948031a5f23b74028401b800e005e000800900ca390c0a84007800e007c06380110936005c032803500d203640038009001a059400d93391ee61ac4027800f15622a6c34180d7054a2ada00dc0110036126c00b804f0885006e00b8065006a01a406c8009001a059400d800d018e013c52d817314cd006e99c8062802f0044032800d02ca002c09880170056036406380250e7a006c5334025806a03ec0078129007e012a00dc011093629bc06b800b00ca00d403480fb000e0024006816507b21a0c1fc8095029e0b6c09593cf14e21bec2ef4017802200ac01a8069102a04b405980c714cd001e0088001002e0044000800d000e006c8d28011000203fc12480570ffe44946d291a1026243d200dc00108f23faa003c00101fe00343028007004a11e49d1855709b654746b487f70ffa512c248883f239e006c80287190bde04744748052804b000400880e72341008e00880248037000469494ef2009005e00b9188801b004400680010036000400880230a62019401a806901b2002401890c31b6e42d4023815100563ebc39b811b254a366c3fe80ad107e4fdc85e4031804614c4032803500d203640048031006e00ac0988db5008d00de00080110012019483d90731b3205447d0873702364a946cd87fd015a20fc9fb90748063008c29880d904c6165c01b801121061cdc01840378bda1732018c00900ca36740a88fa28047004401880c5014e1224a2380228063000407f801f889e1a3c00f402380ee04c405f401b889e039c00f868f2181002e008801680031e34005822f0036031c0a180430042036400d800b045e01943c680c7089e050c0008153006e02aa00dc00b045e019400d80c7004600f418b806b00ba00e40cf803100bd00e6015801a8063019422780df0012207ca3183310241008e008800b018e113c03280df0f1a08bc0119261003d008e24e8035001d0076008857a80370044010800b00ca042c01a80690246006c00e8115015e015200ec00b00f2031c07382370119006e298808b046e01da000c0650001002e008800d0022006c01c878d003a002c2bd803100221e342bd8045004601cc1b340318022189c087876a80170194009806d006a0364014806900c201fc0188065006a03ec06c80090126024404d8129089e002c18b804b28c602c2030c03500d2019c018c0310125007600d8039003a0184004806500de1bf40a8406f8f1a01cc032803500d2036407c800900e201d4037803180624372037c02900de013c08880f280eb0d9ca94853908ce193c09f4071805201c2039c00900ca1bec0a8407180ca00d407d813501b101be00886ab0d6a1d92030c01d008a00443c6857b00ca06c403086df02f249b448f839b060a0284093812d08ee1262033c0350052009e01381e5001d011602280d8803b01bc03380650f1a01b400e8271089e0ea402781c3037206f417180b5009501b6008806c80df004403380650f1a01bc036c013102a01b2037d4bb083e01ca036c011093629b453780d707ce186a033c0110f1a008c03380170af5019e008878d00ce035c30d83e7036229b4573817902ea297a033c01109362bfc57187a115e5008e008878d004615ec030c06115de2bb43c98ae680c3018459187ad161501863ca87a11611008e0088013102a29f4536879514f5006e01c80650f1a044c04c80370046045c1d0833b06720184033803b0022126c3c6857b069a006c27d85650c3602247d540678022005c3c68065004600dc19c803a80c3004403280370672044c08b8061002e00440328127014201c403492130a7e262423840618022019401b8339067604942bd844b0bb9011600880650f1a15ec0a3865508e10106008805102a2205201cc039157a0104557879f0f2a1e843cd8ab715762ad455c925d105e0132020c02100ca1e3400cc0370046006201cc0650f1a00e4000c001003900e601080650f1a010401c8aae8083) (ReplayFast.packedGroup 4 0x15c05b932900750016005802100ca00fc006855b0009005e0328021226a130c265806b007202dc008400f801e0054005802100aa1ff441f80170912540c90390bd0b2e41d2007c021002a019400780550ffa20b4298806f00e9003e00a80c7002a038c02d87ff0fde006c02e800f0472014a00dc0150016016c3fe883f0912540c90380830b2e030a009c02f0011002e009800980020104003800b06da02b4040805104f6002405b8069003601c4101401b802a002c09887890082001c00080e300160db4056800900aa1ffc329827b00360132005c0210015005e0328561002e0162005c0070082007400580330b8209ec043804c8017007c05b800a803f001c00087010dfa0084028856d0e22052200ece31000e022406c4017a46e001200ac01f0003000400a8131006d005600b802100e600040228015007a009c07a805e8033013c06380608003005c010800b000200742ad801900c5017e02f80e7006d0226015804680df158400240658246001a020c03500dd001e01a8006806f008401b401b83e2006a012c065004900660328018801300240328040808f0024023402f80ca00ba008c0110c3500060009188810b00442dd408180ca04e203fc01106dd01ee004808e80f300443b440778012043203ac0112a5d01ce00080fe80e3)) (q (ReplayFast.packedGroup 2 0x140058115001a36a405b400d802a0084002800b02360454008809f1f423ebc2768fa28017005401080050046002c042806b001a0124008802d09da012a006c02101b2004c00a800100f201fc03684050031002e004803500520e0c14e80b6800b019400a800b004201543fe882d001e001400b80670096) (q (ReplayFast.packedGroup 1 0x11c0108005005600047b9800280030104009800901b200540108001000a00ac03e811100ee01ec35586b50df6009401880430d0603b43f040058042) (ReplayFast.packedGroup 0 0x36400380050056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30286 : (runProg 6 (evenMask 217) (s30286,get4 s30286 0) p30286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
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
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h34 h36 h38 h44 h72 h78 h85 h98 h99 h104 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u6 (R u1 Z42 1) 6) 34)
  have u70 := (R u6 Z247 6)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u34 Z1820 34) 36) 44)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s30286 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3380,(R Z7289 u52 52),(R u1 Z9 1)⟩,⟨Z1018,Z4546,Z1018,Z1018⟩,⟨Z1643,Z5388,Z1643,Z1643⟩,⟨(R u101 Z2740 101),Z6473,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3633,(R (R (R Z7414 u35 35) u85 85) u99 99),(R u65 Z443 65)⟩,⟨Z1193,(R (R Z4769 u8 8) u72 72),Z1193,Z1193⟩,⟨Z2112,Z5703,Z2112,Z2112⟩,⟨Z2892,(R (R Z6751 u4 4) u85 85),Z2892,Z2892⟩⟩,⟨⟨Z675,Z3891,(R Z7572 u85 85),Z675⟩,⟨(R u91 Z1379 91),(R (R Z4876 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2339,(R (R (R Z5996 u4 4) u35 35) u99 99),Z2339,Z2339⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6875 u4 4),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4198,(R (R Z7786 u35 35) u99 99),(R Z801 u8 8)⟩,⟨Z1517,(R Z5104 u78 78),Z1517,Z1517⟩,⟨(R u121 Z2516 121),Z6269,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3257,Z7165,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3458,Z7318,(R u65 Z31 65)⟩,⟨Z1037,Z4628,Z1037,Z1037⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5455,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2790,(R (R Z6578 u35 35) u99 99),Z2790,Z2790⟩⟩,⟨⟨(R Z508 u78 78),Z3747,Z7441,(R Z508 u78 78)⟩,⟨Z1214,(R (R Z4788 u8 8) u72 72),Z1214,Z1214⟩,⟨(R Z2168 u98 98),Z5796,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2923 57),(R Z6777 u4 4),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z694,(R (R Z4008 u8 8) u72 72),(R Z7620 u85 85),Z694⟩,⟨(R u27 Z1397 27),(R (R Z4902 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2380 u78 78),Z6113,(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨(R u121 Z3136 121),Z7054,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4272,(R Z7839 u52 52),(R u65 Z866 65)⟩,⟨Z1541,(R Z5157 u78 78),Z1541,Z1541⟩,⟨Z2574,Z6304,Z2574,Z2574⟩,⟨Z3274,Z7188,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z175,Z3525,(R Z7349 u52 52),Z175⟩,⟨(R u6 Z1107 6),Z4704,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R u101 Z1898 101),Z5487,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2824,(R (R Z6599 u35 35) u99 99),Z2824,Z2824⟩⟩,⟨⟨Z560,Z3817,(R Z7485 u52 52),Z560⟩,⟨(R Z1248 u72 72),(R (R Z4815 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2233 44),Z5832,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2941 121),(R (R Z6807 u4 4) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z754,(R (R Z4046 u8 8) u72 72),(R (R (R Z7656 u35 35) u52 52) u99 99),Z754⟩,⟨(R u91 Z1430 91),Z5025,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2424,Z6165,Z2424,Z2424⟩,⟨Z3181,Z7093,Z3181,Z3181⟩⟩,⟨⟨Z924,Z4378,Z924,Z924⟩,⟨(R u27 Z1571 27),(R Z5191 u78 78),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2641 u99 99),(R Z6350 u85 85),(R Z2641 u99 99),(R Z2641 u99 99)⟩,⟨Z3295,(R Z7221 u85 85),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z3589,Z7391,(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1147 u70 70),(R (R Z4742 u8 8) u72 72),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u101 Z1998 101),Z5556,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2856,(R Z6698 u52 52),Z2856,Z2856⟩⟩,⟨⟨(R Z617 u108 108),Z3862,(R (R Z7533 u35 35) u99 99),(R Z617 u108 108)⟩,⟨Z1330,(R (R Z4848 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u37 Z2285 37),Z5946,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2974 121),(R Z6833 u4 4),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z775,Z4112,(R (R Z7700 u35 35) u99 99),Z775⟩,⟨Z1501,(R Z5079 u78 78),Z1501,Z1501⟩,⟨(R u44 Z2448 44),Z6209,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3203,Z7116,Z3203,Z3203⟩⟩,⟨⟨(R u91 Z970 91),Z4486,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1621,Z5288,Z1621,Z1621⟩,⟨(R Z2696 u100 100),(R Z6432 u85 85),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3312,(R (R Z7259 u35 35) u99 99),Z3312,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3388,(R Z7294 u85 85),(R u65 Z19 65)⟩,⟨Z1025,Z4592,Z1025,Z1025⟩,⟨Z1647,Z5424,Z1647,Z1647⟩,⟨Z2760,Z6484,Z2760,Z2760⟩⟩,⟨⟨Z471,Z3641,(R Z7422 u85 85),Z471⟩,⟨(R Z1197 u85 85),(R (R Z4773 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 (R u34 Z2128 34) 44),Z5731,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨Z2896,(R Z6759 u4 4),Z2896,Z2896⟩⟩,⟨⟨(R u6 Z680 6),(R (R (R Z3980 u8 8) u72 72) u78 78),(R Z7576 u85 85),(R u6 Z680 6)⟩,⟨(R u91 Z1383 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2348,(R Z6011 u4 4),Z2348,Z2348⟩,⟨Z3096,(R (R Z6879 u4 4) u52 52),Z3096,Z3096⟩⟩,⟨⟨Z810,Z4210,(R (R Z7790 u35 35) u99 99),Z810⟩,⟨Z1522,(R Z5115 u78 78),Z1522,Z1522⟩,⟨(R u121 Z2529 121),Z6276,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3262,(R Z7169 u52 52),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3469,(R Z7326 u85 85),(R u65 Z63 65)⟩,⟨(R Z1066 u5 5),Z4644,(R Z1066 u5 5),(R Z1066 u5 5)⟩,⟨(R u37 Z1880 37),Z5461,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2796,(R (R Z6582 u35 35) u99 99),Z2796,Z2796⟩⟩,⟨⟨Z512,Z3756,(R (R (R Z7457 u35 35) u52 52) u99 99),Z512⟩,⟨(R Z1224 u8 8),(R (R Z4799 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2219 u108 108),Z5804,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2929 57),(R Z6787 u4 4),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z728,(R (R Z4020 u8 8) u72 72),(R Z7624 u85 85),Z728⟩,⟨(R u27 Z1401 27),(R Z4914 u78 78),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2389,Z6125,Z2389,Z2389⟩,⟨(R u121 Z3143 121),Z7065,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z894,Z4308,Z7846,Z894⟩,⟨(R Z1549 u78 78),(R Z5163 u78 78),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2585,(R (R Z6316 u35 35) u99 99),Z2585,Z2585⟩,⟨Z3278,(R (R Z7193 u35 35) u99 99),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3550,(R (R Z7365 u35 35) u99 99),(R (R Z190 u72 72) u100 100)⟩,⟨(R u6 Z1111 6),Z4716,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u101 Z1903 101),Z5492,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2830,(R Z6658 u52 52),Z2830,Z2830⟩⟩,⟨⟨Z592,Z3824,(R (R (R Z7492 u35 35) u85 85) u99 99),Z592⟩,⟨Z1254,(R (R Z4822 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u44 (R u36 Z2237 36) 44),Z5866,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u121 Z2945 121),(R (R (R Z6814 u4 4) u52 52) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z759,Z4060,Z7673,Z759⟩,⟨Z1469,Z5033,Z1469,Z1469⟩,⟨Z2431,Z6169,Z2431,Z2431⟩,⟨Z3187,(R Z7101 u85 85),Z3187,Z3187⟩⟩,⟨⟨Z930,Z4404,Z930,Z930⟩,⟨(R u91 Z1585 91),Z5211,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2674,(R (R Z6366 u35 35) u99 99),Z2674,Z2674⟩,⟨Z3299,(R Z7226 u85 85),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3595,Z7396,(R Z348 u72 72)⟩,⟨Z1154,(R (R (R Z4754 u8 8) u72 72) u78 78),Z1154,Z1154⟩,⟨(R u104 (R Z2058 u100 100) 104),Z5584,(R u104 (R Z2058 u100 100) 104),(R u104 (R Z2058 u100 100) 104)⟩,⟨Z2861,(R Z6736 u4 4),Z2861,Z2861⟩⟩,⟨⟨(R Z639 u5 5),Z3873,(R (R Z7537 u35 35) u99 99),(R Z639 u5 5)⟩,⟨Z1350,(R (R Z4855 u8 8) u72 72),Z1350,Z1350⟩,⟨Z2299,(R Z5961 u4 4),Z2299,Z2299⟩,⟨(R u121 Z2978 121),(R (R (R Z6850 u4 4) u35 35) u99 99),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z780,(R Z4132 u78 78),(R (R Z7704 u35 35) u99 99),Z780⟩,⟨Z1505,(R Z5089 u78 78),Z1505,Z1505⟩,⟨Z2464,Z6231,Z2464,Z2464⟩,⟨Z3207,(R (R Z7140 u35 35) u99 99),Z3207,Z3207⟩⟩,⟨⟨(R u91 Z979 91),Z4508,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1627,Z5308,Z1627,Z1627⟩,⟨Z2700,(R Z6440 u85 85),Z2700,Z2700⟩,⟨Z3316,(R (R Z7263 u35 35) u99 99),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,Z7301,(R u65 Z23 65)⟩,⟨Z1029,Z4604,Z1029,Z1029⟩,⟨Z1652,Z5431,Z1652,Z1652⟩,⟨Z2771,(R (R Z6497 u35 35) u99 99),Z2771,Z2771⟩⟩,⟨⟨(R Z481 u2 2),Z3668,Z7429,(R Z481 u2 2)⟩,⟨Z1201,(R (R Z4778 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u34 Z2134 34),Z5750,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u104 Z2901 104),(R Z6763 u4 4),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z684,(R (R Z3990 u8 8) u72 72),(R Z7585 u85 85),Z684⟩,⟨(R u91 Z1388 91),(R (R Z4891 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2354 u38 38),(R (R Z6016 u4 4) u52 52),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3102 u108 108),(R Z6883 u4 4),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4238,(R (R Z7794 u35 35) u99 99),(R (R Z825 u72 72) u78 78)⟩,⟨Z1527,(R Z5129 u78 78),Z1527,Z1527⟩,⟨(R u34 Z2547 34),Z6286,(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3266,Z7173,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3495,(R (R Z7334 u35 35) u99 99),(R u1 Z99 1)⟩,⟨Z1096,Z4664,Z1096,Z1096⟩,⟨(R u101 Z1890 101),Z5475,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2802,(R (R (R Z6588 u35 35) u52 52) u99 99),Z2802,Z2802⟩⟩,⟨⟨(R u91 Z541 91),Z3784,Z7474,(R u91 Z541 91)⟩,⟨Z1229,(R (R Z4804 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u44 (R u36 Z2225 36) 44),Z5811,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u121 Z2933 121),(R Z6795 u4 4),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z737,(R (R Z4028 u8 8) u72 72),(R Z7632 u85 85),Z737⟩,⟨(R u91 Z1422 91),Z4957,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2404,Z6146,Z2404,Z2404⟩,⟨Z3155,(R (R Z7073 u35 35) u99 99),Z3155,Z3155⟩⟩,⟨⟨(R Z906 u2 2),Z4320,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1553,(R Z5175 u78 78),Z1553,Z1553⟩,⟨(R Z2591 u98 98),(R Z6333 u52 52),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3282,Z7201,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3568,(R (R Z7369 u35 35) u99 99),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1132,Z4726,Z1132,Z1132⟩,⟨(R u101 Z1939 101),Z5498,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2837,Z6666,Z2837,Z2837⟩⟩,⟨⟨Z603,Z3833,(R Z7498 u85 85),Z603⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4826 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 (R u36 Z2241 36) 44),Z5871,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u57 Z2949 57),(R (R (R Z6820 u4 4) u35 35) u99 99),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z764,Z4072,Z7677,Z764⟩,⟨Z1477,(R Z5065 u78 78),Z1477,Z1477⟩,⟨Z2435,Z6179,Z2435,Z2435⟩,⟨Z3194,(R Z7105 u85 85),Z3194,Z3194⟩⟩,⟨⟨Z934,Z4436,Z934,Z934⟩,⟨(R u91 Z1592 91),Z5221,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2680,Z6390,Z2680,Z2680⟩,⟨Z3303,Z7233,Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z406,Z3604,(R (R Z7402 u35 35) u99 99),Z406⟩,⟨Z1160,(R (R (R Z4760 u8 8) u72 72) u78 78),Z1160,Z1160⟩,⟨(R u104 (R (R Z2062 u72 72) u100 100) 104),Z5606,(R u104 (R (R Z2062 u72 72) u100 100) 104),(R u104 (R (R Z2062 u72 72) u100 100) 104)⟩,⟨(R (R Z2880 u40 40) u52 52),(R Z6743 u4 4),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨(R Z665 u78 78),Z3877,Z7554,(R Z665 u78 78)⟩,⟨Z1354,(R (R Z4868 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u101 Z2311 101),(R Z5976 u4 4),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2982 121),(R (R (R Z6854 u4 4) u35 35) u99 99),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z787,(R Z4162 u78 78),Z7721,Z787⟩,⟨Z1509,(R Z5094 u78 78),Z1509,Z1509⟩,⟨Z2471,(R Z6241 u85 85),Z2471,Z2471⟩,⟨Z3211,(R (R Z7144 u35 35) u99 99),Z3211,Z3211⟩⟩,⟨⟨Z989,Z4524,Z989,Z989⟩,⟨Z1631,Z5331,Z1631,Z1631⟩,⟨(R u37 Z2714 37),Z6449,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3337,Z7280,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3445,(R Z7307 u85 85),(R u65 Z27 65)⟩,⟨Z1033,Z4614,Z1033,Z1033⟩,⟨Z1656,Z5443,Z1656,Z1656⟩,⟨(R Z2778 u38 38),(R Z6517 u52 52),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z499,Z3742,Z7433,Z499⟩,⟨Z1206,(R (R Z4783 u8 8) u72 72),Z1206,Z1206⟩,⟨(R (R Z2164 u98 98) u108 108),Z5792,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u104 Z2905 104),(R Z6773 u4 4),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u6 Z688 6),(R (R Z4000 u8 8) u72 72),(R (R (R Z7602 u35 35) u85 85) u99 99),(R u6 Z688 6)⟩,⟨(R u91 Z1392 91),(R (R Z4896 u8 8) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2376,Z6101,Z2376,Z2376⟩,⟨(R u57 Z3110 57),(R Z7049 u52 52),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z830,Z4250,Z7834,Z830⟩,⟨Z1533,(R Z5136 u78 78),Z1533,Z1533⟩,⟨(R u34 Z2561 34),Z6296,(R u34 Z2561 34),(R u34 Z2561 34)⟩,⟨Z3270,(R (R Z7179 u35 35) u99 99),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3517,Z7340,(R u65 Z117 65)⟩,⟨Z1102,Z4684,Z1102,Z1102⟩,⟨(R u101 Z1894 101),Z5479,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2806,(R (R Z6594 u35 35) u99 99),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z550 91),Z3810,Z7478,(R u91 Z550 91)⟩,⟨Z1236,(R (R Z4810 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u44 Z2229 44),Z5815,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2937 121),(R Z6803 u4 4),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z749,(R (R Z4038 u8 8) u72 72),Z7640,Z749⟩,⟨(R u91 Z1426 91),Z4965,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2412,(R Z6154 u52 52),Z2412,Z2412⟩,⟨Z3174,Z7081,Z3174,Z3174⟩⟩,⟨⟨Z914,Z4342,Z914,Z914⟩,⟨(R u27 Z1560 27),(R Z5187 u78 78),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2616 u52 52),Z6341,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3291,Z7212,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z3575,Z7386,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R (R Z1142 u70 70) u85 85),(R (R (R Z4733 u8 8) u72 72) u78 78),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u37 Z1974 37),Z5507,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2852,Z6688,Z2852,Z2852⟩⟩,⟨⟨(R Z613 u108 108),Z3858,Z7507,(R Z613 u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4843 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2276,(R Z5902 u85 85),Z2276,Z2276⟩,⟨(R u57 Z2953 57),(R Z6826 u4 4),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z771,Z4090,(R Z7682 u52 52),Z771⟩,⟨Z1496,(R Z5072 u78 78),Z1496,Z1496⟩,⟨(R u44 Z2441 44),Z6189,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3199,Z7112,Z3199,Z3199⟩⟩,⟨⟨(R u27 Z945 27),Z4456,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1606,Z5278,Z1606,Z1606⟩,⟨Z2688,(R (R (R Z6413 u35 35) u85 85) u99 99),Z2688,Z2688⟩,⟨Z3307,Z7237,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z424 1),Z3616,Z7408,(R u1 Z424 1)⟩,⟨Z1181,(R (R (R Z4765 u8 8) u72 72) u78 78),Z1181,Z1181⟩,⟨(R u121 Z2100 121),Z5672,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u104 Z2888 104),(R Z6747 u4 4),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z670,Z3882,Z7560,Z670⟩,⟨(R u27 Z1367 27),(R (R Z4872 u8 8) u72 72),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u101 Z2320 101),(R Z5988 u4 4),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6871 u4 4),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z796,(R Z4178 u78 78),(R (R Z7782 u35 35) u99 99),Z796⟩,⟨Z1513,(R Z5099 u78 78),Z1513,Z1513⟩,⟨(R u104 Z2481 104),Z6250,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3233,Z7161,Z3233,Z3233⟩⟩,⟨⟨(R (R Z1013 u4 4) u52 52),Z4538,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨Z1636,Z5383,Z1636,Z1636⟩,⟨(R u101 Z2729 101),(R (R Z6460 u35 35) u99 99),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3373,Z7285,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3382,Z7290,(R u1 Z10 1)⟩,⟨Z1019,Z4548,Z1019,Z1019⟩,⟨Z1644,Z5389,Z1644,Z1644⟩,⟨(R Z2748 u85 85),(R Z6477 u52 52),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u65 Z450 65),Z3635,(R Z7417 u85 85),(R u65 Z450 65)⟩,⟨Z1194,(R (R Z4770 u8 8) u72 72),Z1194,Z1194⟩,⟨Z2117,Z5705,Z2117,Z2117⟩,⟨(R u104 Z2893 104),(R Z6752 u4 4),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u6 Z676 6),(R (R Z3974 u8 8) u72 72),(R Z7573 u85 85),(R u6 Z676 6)⟩,⟨(R u91 Z1380 91),(R (R Z4882 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2341,(R Z6005 u4 4),Z2341,Z2341⟩,⟨Z3052,(R Z6876 u4 4),Z3052,Z3052⟩⟩,⟨⟨(R Z802 u8 8),Z4202,(R (R (R Z7787 u35 35) u52 52) u99 99),(R Z802 u8 8)⟩,⟨Z1518,(R Z5109 u78 78),Z1518,Z1518⟩,⟨(R u121 Z2519 121),Z6272,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3258,Z7166,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3460,(R Z7320 u85 85),(R u65 Z32 65)⟩,⟨Z1044,Z4636,Z1044,Z1044⟩,⟨(R u36 (R u34 Z1726 34) 36),Z5456,(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨Z2792,(R (R Z6579 u35 35) u99 99),Z2792,Z2792⟩⟩,⟨⟨Z509,Z3749,Z7442,Z509⟩,⟨Z1216,(R (R Z4795 u8 8) u72 72),Z1216,Z1216⟩,⟨(R (R Z2169 u98 98) u108 108),Z5798,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 Z2925 57),(R Z6779 u4 4),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z724,(R (R Z4014 u8 8) u72 72),(R Z7621 u85 85),Z724⟩,⟨(R u27 Z1398 27),(R (R Z4903 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2381 u78 78),(R Z6117 u85 85),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u121 Z3137 121),Z7056,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4280,Z7840,(R u65 Z872 65)⟩,⟨Z1544,(R Z5158 u78 78),Z1544,Z1544⟩,⟨Z2578,Z6305,Z2578,Z2578⟩,⟨Z3275,(R Z7189 u85 85),Z3275,Z3275⟩⟩⟩,⟨⟨⟨Z181,Z3540,Z7350,Z181⟩,⟨Z1108,Z4710,Z1108,Z1108⟩,⟨(R u101 Z1899 101),Z5488,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2827,(R (R Z6600 u35 35) u99 99),Z2827,Z2827⟩⟩,⟨⟨Z565,Z3818,Z7487,Z565⟩,⟨(R Z1250 u72 72),(R (R Z4817 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 (R u36 Z2234 36) 44),Z5837,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u121 Z2942 121),(R (R (R (R Z6809 u4 4) u35 35) u85 85) u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z755,(R (R Z4048 u8 8) u72 72),(R (R Z7657 u35 35) u99 99),Z755⟩,⟨Z1447,Z5026,Z1447,Z1447⟩,⟨Z2427,Z6166,Z2427,Z2427⟩,⟨Z3183,Z7094,Z3183,Z3183⟩⟩,⟨⟨Z926,Z4380,Z926,Z926⟩,⟨(R u27 Z1572 27),Z5199,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2642,Z6353,Z2642,Z2642⟩,⟨Z3296,(R Z7222 u85 85),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z3591,(R Z7392 u52 52),(R (R Z323 u5 5) u8 8)⟩,⟨Z1148,(R (R (R Z4751 u8 8) u72 72) u78 78),Z1148,Z1148⟩,⟨(R u101 Z1999 101),Z5574,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2857,Z6702,Z2857,Z2857⟩⟩,⟨⟨Z618,Z3864,(R (R Z7534 u35 35) u99 99),Z618⟩,⟨Z1344,(R (R Z4850 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u37 Z2287 37),(R Z5957 u4 4),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2975 121),(R Z6834 u4 4),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z776,Z4116,(R (R (R Z7701 u35 35) u52 52) u99 99),Z776⟩,⟨Z1502,(R Z5082 u78 78),Z1502,Z1502⟩,⟨Z2451,Z6210,Z2451,Z2451⟩,⟨Z3204,(R (R Z7119 u35 35) u99 99),Z3204,Z3204⟩⟩,⟨⟨(R u91 Z971 91),Z4502,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1622,Z5292,Z1622,Z1622⟩,⟨(R Z2697 u100 100),(R (R Z6433 u52 52) u85 85),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3313,(R (R Z7260 u35 35) u99 99),Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3390,Z7295,(R u65 Z20 65)⟩,⟨Z1026,Z4594,Z1026,Z1026⟩,⟨Z1648,Z5425,Z1648,Z1648⟩,⟨Z2764,Z6485,Z2764,Z2764⟩⟩,⟨⟨Z472,Z3661,Z7423,Z472⟩,⟨(R Z1198 u85 85),(R (R Z4775 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2130 44),Z5735,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u104 Z2897 104),(R (R Z6760 u4 4) u52 52),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z681,(R (R Z3982 u8 8) u72 72),(R (R (R Z7579 u35 35) u85 85) u99 99),Z681⟩,⟨(R u91 Z1384 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2350 u38 38),(R (R Z6013 u4 4) u52 52),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3099 u108 108),(R (R Z6880 u4 4) u52 52),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z813,Z4220,(R (R (R Z7791 u35 35) u52 52) u99 99),Z813⟩,⟨Z1523,(R Z5116 u78 78),Z1523,Z1523⟩,⟨(R u121 Z2532 121),(R Z6277 u52 52),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3263,Z7170,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3470,(R Z7329 u85 85),(R u65 Z64 65)⟩,⟨(R Z1067 u5 5),Z4648,(R Z1067 u5 5),(R Z1067 u5 5)⟩,⟨(R u37 Z1885 37),Z5462,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2797,(R (R (R Z6585 u35 35) u52 52) u99 99),Z2797,Z2797⟩⟩,⟨⟨(R u27 Z518 27),Z3763,(R (R Z7458 u35 35) u99 99),(R u27 Z518 27)⟩,⟨(R Z1225 u8 8),(R (R Z4800 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2220 u99 99) u108 108),Z5807,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2930 121),(R Z6790 u4 4),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z731,(R (R Z4022 u8 8) u72 72),(R Z7625 u85 85),Z731⟩,⟨(R u27 Z1403 27),Z4922,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2392,(R (R Z6133 u35 35) u99 99),Z2392,Z2392⟩,⟨(R u121 Z3144 121),Z7066,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z896,Z4312,Z7848,Z896⟩,⟨(R Z1550 u78 78),(R Z5165 u78 78),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R Z2588 u98 98),Z6325,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3279,Z7196,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3563,(R (R (R Z7366 u35 35) u52 52) u99 99),(R Z191 u100 100)⟩,⟨(R u6 Z1112 6),Z4720,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u101 Z1904 101),Z5493,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2831,Z6662,Z2831,Z2831⟩⟩,⟨⟨Z593,Z3825,(R Z7495 u85 85),Z593⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4823 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R u36 Z2238 36) 44),Z5868,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨Z2946,(R (R Z6815 u4 4) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z760,Z4062,(R Z7674 u52 52),Z760⟩,⟨Z1470,Z5039,Z1470,Z1470⟩,⟨Z2432,Z6170,Z2432,Z2432⟩,⟨Z3188,(R Z7102 u85 85),Z3188,Z3188⟩⟩,⟨⟨Z931,Z4412,Z931,Z931⟩,⟨(R u91 Z1586 91),Z5213,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2675,(R (R Z6368 u35 35) u99 99),Z2675,Z2675⟩,⟨Z3300,Z7227,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3596,Z7397,(R Z349 u72 72)⟩,⟨Z1155,(R (R (R Z4755 u8 8) u72 72) u78 78),Z1155,Z1155⟩,⟨(R u104 (R (R Z2059 u72 72) u100 100) 104),Z5586,(R u104 (R (R Z2059 u72 72) u100 100) 104),(R u104 (R (R Z2059 u72 72) u100 100) 104)⟩,⟨Z2863,(R Z6737 u4 4),Z2863,Z2863⟩⟩,⟨⟨(R Z640 u5 5),Z3874,(R (R Z7538 u35 35) u99 99),(R Z640 u5 5)⟩,⟨Z1351,(R (R Z4856 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u101 Z2304 101),(R Z5963 u4 4),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2979 121),(R (R (R Z6851 u4 4) u35 35) u99 99),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z781,(R Z4140 u78 78),Z7718,Z781⟩,⟨Z1506,(R Z5090 u78 78),Z1506,Z1506⟩,⟨Z2465,Z6232,Z2465,Z2465⟩,⟨Z3208,(R (R (R Z7141 u35 35) u52 52) u99 99),Z3208,Z3208⟩⟩,⟨⟨(R u91 Z980 91),Z4512,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1628,Z5312,Z1628,Z1628⟩,⟨(R u37 Z2703 37),(R Z6442 u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3317,(R (R Z7264 u35 35) u99 99),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3420,(R Z7303 u52 52),(R u65 Z24 65)⟩,⟨Z1030,Z4608,Z1030,Z1030⟩,⟨Z1653,Z5432,Z1653,Z1653⟩,⟨(R Z2774 u38 38),Z6509,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z484 u2 2),Z3670,(R Z7430 u52 52),(R Z484 u2 2)⟩,⟨Z1202,(R (R Z4780 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u34 Z2135 34),Z5751,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u104 Z2902 104),(R (R Z6766 u4 4) u85 85),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u6 Z685 6),(R (R Z3992 u8 8) u72 72),(R (R (R Z7599 u35 35) u85 85) u99 99),(R u6 Z685 6)⟩,⟨(R u91 Z1389 91),(R (R Z4892 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2355 u38 38),(R Z6018 u4 4),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3103 u108 108),Z7037,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4242,(R (R Z7795 u35 35) u99 99),(R (R Z827 u72 72) u78 78)⟩,⟨Z1528,(R Z5131 u78 78),Z1528,Z1528⟩,⟨(R u34 Z2551 34),Z6289,(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3267,Z7174,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3508,Z7337,(R u1 Z100 1)⟩,⟨(R u6 Z1098 6),Z4668,(R u6 Z1098 6),(R u6 Z1098 6)⟩,⟨(R u101 Z1891 101),Z5476,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2803,(R (R Z6590 u35 35) u99 99),Z2803,Z2803⟩⟩,⟨⟨(R u91 Z544 91),Z3786,(R Z7475 u52 52),(R u91 Z544 91)⟩,⟨Z1231,(R (R Z4805 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u44 Z2226 44),Z5812,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2934 121),(R (R (R Z6797 u4 4) u35 35) u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z739,(R (R Z4032 u8 8) u72 72),(R (R Z7634 u35 35) u99 99),Z739⟩,⟨(R u91 Z1423 91),Z4959,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2405,Z6149,Z2405,Z2405⟩,⟨Z3158,(R Z7078 u52 52),Z3158,Z3158⟩⟩,⟨⟨(R Z908 u2 2),Z4326,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u27 Z1554 27),(R Z5176 u78 78),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2592 u98 98),(R Z6334 u52 52),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3283,Z7203,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3569,Z7383,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1134,Z4728,Z1134,Z1134⟩,⟨Z1958,Z5504,Z1958,Z1958⟩,⟨Z2840,Z6668,Z2840,Z2840⟩⟩,⟨⟨Z605,Z3839,(R Z7499 u85 85),Z605⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4829 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2242 44),Z5872,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2950 57),(R Z6823 u4 4),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z765,Z4078,(R Z7678 u52 52),Z765⟩,⟨Z1483,(R Z5066 u78 78),Z1483,Z1483⟩,⟨(R u44 Z2436 44),(R Z6181 u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3195,(R Z7106 u85 85),Z3195,Z3195⟩⟩,⟨⟨Z935,Z4440,Z935,Z935⟩,⟨(R u91 Z1596 91),Z5233,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2682,(R Z6401 u85 85),Z2682,Z2682⟩,⟨Z3304,(R Z7234 u52 52),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z408 1),Z3613,Z7405,(R u1 Z408 1)⟩,⟨Z1164,(R (R (R Z4761 u8 8) u72 72) u78 78),Z1164,Z1164⟩,⟨(R u104 (R (R Z2063 u72 72) u100 100) 104),Z5617,(R u104 (R (R Z2063 u72 72) u100 100) 104),(R u104 (R (R Z2063 u72 72) u100 100) 104)⟩,⟨(R Z2881 u52 52),(R (R Z6744 u4 4) u52 52),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R Z666 u78 78),Z3879,Z7555,(R Z666 u78 78)⟩,⟨Z1355,(R (R Z4869 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u101 Z2313 101),(R (R Z5977 u4 4) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z6855 u4 4) u35 35) u99 99),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z789,(R Z4164 u78 78),(R Z7723 u52 52),Z789⟩,⟨Z1510,(R Z5095 u78 78),Z1510,Z1510⟩,⟨(R u104 Z2475 104),Z6245,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3214,Z7158,Z3214,Z3214⟩⟩,⟨⟨Z990,Z4526,Z990,Z990⟩,⟨Z1632,Z5338,Z1632,Z1632⟩,⟨(R u37 Z2716 37),Z6452,(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3339,Z7281,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3446,Z7308,(R u65 Z28 65)⟩,⟨Z1034,Z4616,Z1034,Z1034⟩,⟨Z1657,Z5445,Z1657,Z1657⟩,⟨(R Z2779 u38 38),(R Z6520 u52 52),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z501,Z3743,(R (R Z7435 u35 35) u99 99),Z501⟩,⟨Z1208,(R (R Z4784 u8 8) u72 72),Z1208,Z1208⟩,⟨(R (R Z2165 u98 98) u108 108),Z5793,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2907,(R Z6774 u4 4),Z2907,Z2907⟩⟩,⟨⟨(R u6 Z689 6),(R (R Z4002 u8 8) u72 72),(R (R (R Z7603 u35 35) u85 85) u99 99),(R u6 Z689 6)⟩,⟨(R u91 Z1393 91),(R (R Z4898 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2377 u78 78),Z6105,(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨(R u57 Z3112 57),Z7050,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u1 Z836 1),Z4254,Z7835,(R u1 Z836 1)⟩,⟨Z1535,(R Z5139 u78 78),Z1535,Z1535⟩,⟨(R Z2563 u52 52),(R Z6297 u85 85),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3271,Z7182,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3519,Z7341,(R u65 Z125 65)⟩,⟨(R u6 Z1103 6),Z4688,(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨(R u101 Z1895 101),Z5480,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2811,(R (R Z6596 u35 35) u99 99),Z2811,Z2811⟩⟩,⟨⟨(R u91 Z554 91),Z3811,(R Z7479 u52 52),(R u91 Z554 91)⟩,⟨Z1240,(R (R Z4811 u8 8) u72 72),Z1240,Z1240⟩,⟨(R u44 Z2230 44),Z5816,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2938 121),(R Z6804 u4 4),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z751,(R (R Z4040 u8 8) u72 72),Z7642,Z751⟩,⟨(R u91 Z1427 91),Z5005,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2414,(R Z6156 u52 52),Z2414,Z2414⟩,⟨Z3178,(R (R Z7086 u35 35) u99 99),Z3178,Z3178⟩⟩,⟨⟨Z918,Z4348,Z918,Z918⟩,⟨(R u27 Z1564 27),(R Z5188 u78 78),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2618 u35 35) u52 52),Z6345,(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,⟨Z3292,Z7214,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),Z3577,(R Z7388 u52 52),(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38)⟩,⟨(R (R Z1144 u70 70) u85 85),(R (R Z4736 u8 8) u72 72),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5508,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2853,(R Z6690 u52 52),Z2853,Z2853⟩⟩,⟨⟨(R Z614 u108 108),Z3859,Z7509,(R Z614 u108 108)⟩,⟨Z1307,(R (R Z4845 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u37 Z2278 37),Z5906,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2955 57),(R Z6827 u4 4),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z772,Z4094,(R Z7683 u52 52),Z772⟩,⟨(R Z1498 u85 85),(R Z5073 u78 78),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2442 44),Z6192,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3200,Z7113,Z3200,Z3200⟩⟩,⟨⟨(R u27 Z954 27),Z4460,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1614,Z5281,Z1614,Z1614⟩,⟨Z2691,(R (R (R Z6414 u35 35) u85 85) u99 99),Z2691,Z2691⟩,⟨Z3308,Z7242,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),Z3619,Z7410,(R u65 Z434 65)⟩,⟨Z1182,(R (R (R Z4766 u8 8) u72 72) u78 78),Z1182,Z1182⟩,⟨(R u121 Z2102 121),Z5676,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2889,(R Z6748 u4 4),Z2889,Z2889⟩⟩,⟨⟨Z672,Z3883,(R Z7562 u52 52),Z672⟩,⟨(R u27 Z1369 27),(R (R Z4873 u8 8) u72 72),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u101 Z2322 101),(R (R (R Z5993 u4 4) u35 35) u99 99),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6872 u4 4),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z798 u8 8),(R Z4180 u78 78),(R (R (R Z7783 u35 35) u52 52) u99 99),(R Z798 u8 8)⟩,⟨Z1514,(R Z5100 u78 78),Z1514,Z1514⟩,⟨(R Z2484 u108 108),Z6252,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3234,Z7162,Z3234,Z3234⟩⟩,⟨⟨(R (R Z1014 u4 4) u52 52),Z4540,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z1640,Z5385,Z1640,Z1640⟩,⟨(R u101 Z2732 101),Z6469,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3375,Z7286,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3384,Z7292,(R u1 Z15 1)⟩,⟨Z1021,Z4550,Z1021,Z1021⟩,⟨Z1645,Z5413,Z1645,Z1645⟩,⟨Z2753,(R Z6478 u52 52),Z2753,Z2753⟩⟩,⟨⟨Z455,Z3637,(R (R Z7419 u52 52) u85 85),Z455⟩,⟨(R Z1195 u85 85),(R (R Z4771 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 (R u34 Z2119 34) 44),Z5718,(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨Z2894,(R (R (R Z6755 u4 4) u35 35) u99 99),Z2894,Z2894⟩⟩,⟨⟨Z678,(R (R Z3976 u8 8) u72 72),(R (R Z7574 u52 52) u85 85),Z678⟩,⟨(R u91 Z1381 91),(R (R Z4883 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2342,(R Z6007 u4 4),Z2342,Z2342⟩,⟨(R Z3074 u52 52),(R Z6877 u4 4),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R Z803 u8 8),Z4204,(R (R Z7788 u35 35) u99 99),(R Z803 u8 8)⟩,⟨Z1520,(R Z5111 u78 78),Z1520,Z1520⟩,⟨(R u121 Z2523 121),Z6273,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3259,(R Z7167 u52 52),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3462,(R Z7321 u85 85),(R u65 Z33 65)⟩,⟨(R Z1063 u5 5),Z4638,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),Z5458,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨Z2793,(R (R Z6580 u35 35) u99 99),Z2793,Z2793⟩⟩,⟨⟨(R Z510 u78 78),Z3750,(R (R Z7455 u35 35) u99 99),(R Z510 u78 78)⟩,⟨Z1219,(R (R Z4796 u8 8) u72 72),Z1219,Z1219⟩,⟨Z2170,Z5799,Z2170,Z2170⟩,⟨(R u57 Z2927 57),(R (R Z6780 u4 4) u85 85),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z725,(R (R Z4016 u8 8) u72 72),(R Z7622 u85 85),Z725⟩,⟨(R u27 Z1399 27),(R Z4910 u78 78),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,(R Z6118 u85 85),Z2382,Z2382⟩,⟨(R u121 Z3138 121),(R (R Z7059 u35 35) u99 99),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4292,Z7841,(R Z878 u85 85)⟩,⟨(R Z1547 u78 78),(R Z5161 u78 78),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2580,(R (R Z6313 u35 35) u99 99),Z2580,Z2580⟩,⟨Z3276,Z7190,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3545,Z7351,(R Z188 u72 72)⟩,⟨(R u6 Z1109 6),Z4712,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u101 Z1901 101),Z5490,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2828,Z6654,Z2828,Z2828⟩⟩,⟨⟨(R u44 Z578 44),Z3820,(R Z7489 u85 85),(R u44 Z578 44)⟩,⟨(R Z1252 u72 72),(R (R Z4819 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2235 44),Z5851,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2943 121),(R (R Z6812 u4 4) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z757,(R Z4052 u78 78),(R (R Z7658 u35 35) u99 99),Z757⟩,⟨Z1455,Z5029,Z1455,Z1455⟩,⟨Z2429,Z6167,Z2429,Z2429⟩,⟨Z3184,(R Z7095 u85 85),Z3184,Z3184⟩⟩,⟨⟨Z927,Z4388,Z927,Z927⟩,⟨(R u91 Z1580 91),Z5201,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2644 u99 99),Z6357,(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3297,(R Z7224 u85 85),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z3593,(R Z7393 u52 52),(R (R Z324 u5 5) u8 8)⟩,⟨Z1151,(R (R (R Z4752 u8 8) u72 72) u78 78),Z1151,Z1151⟩,⟨(R u101 Z2000 101),Z5576,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2858,(R Z6732 u4 4),Z2858,Z2858⟩⟩,⟨⟨Z621,Z3866,(R (R (R Z7535 u35 35) u52 52) u99 99),Z621⟩,⟨Z1345,(R (R Z4851 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u37 Z2290 37),(R Z5958 u4 4),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2976 121),(R (R Z6835 u4 4) u52 52),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z777,Z4120,(R (R Z7702 u35 35) u99 99),Z777⟩,⟨Z1503,(R Z5084 u78 78),Z1503,Z1503⟩,⟨(R u44 Z2454 44),Z6212,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3205,(R Z7124 u52 52),Z3205,Z3205⟩⟩,⟨⟨(R u91 Z973 91),Z4504,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1623,Z5305,Z1623,Z1623⟩,⟨(R Z2698 u100 100),(R (R Z6434 u52 52) u85 85),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3314,(R (R (R Z7261 u35 35) u52 52) u99 99),Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,Z7296,(R u65 Z21 65)⟩,⟨Z1027,Z4596,Z1027,Z1027⟩,⟨Z1649,Z5427,Z1649,Z1649⟩,⟨Z2766,Z6488,Z2766,Z2766⟩⟩,⟨⟨Z475,Z3663,(R (R Z7425 u35 35) u99 99),Z475⟩,⟨Z1199,(R (R Z4776 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u44 (R u34 Z2131 34) 44),Z5747,(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,⟨Z2898,(R Z6761 u4 4),Z2898,Z2898⟩⟩,⟨⟨(R u6 Z682 6),(R (R Z3984 u8 8) u72 72),(R Z7582 u85 85),(R u6 Z682 6)⟩,⟨(R u91 Z1385 91),(R (R Z4889 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2351 u38 38),(R (R Z6014 u4 4) u52 52),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3100,(R Z6881 u4 4),Z3100,Z3100⟩⟩,⟨⟨Z822,Z4222,(R (R (R Z7792 u35 35) u52 52) u99 99),Z822⟩,⟨Z1524,(R Z5118 u78 78),Z1524,Z1524⟩,⟨Z2537,(R Z6278 u52 52),Z2537,Z2537⟩,⟨Z3264,Z7171,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3472,(R Z7330 u85 85),(R u65 Z69 65)⟩,⟨(R Z1068 u5 5),Z4660,(R Z1068 u5 5),(R Z1068 u5 5)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z5473,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨Z2800,(R (R (R Z6586 u35 35) u52 52) u99 99),Z2800,Z2800⟩⟩,⟨⟨(R u27 Z522 27),Z3775,(R (R Z7459 u35 35) u99 99),(R u27 Z522 27)⟩,⟨(R Z1227 u8 8),(R (R Z4801 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2221 u99 99) u108 108),Z5808,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 Z2931 121),(R (R Z6793 u4 4) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z732,(R (R Z4024 u8 8) u72 72),(R (R Z7627 u52 52) u85 85),Z732⟩,⟨(R u27 Z1404 27),Z4952,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2398,(R (R Z6134 u35 35) u99 99),Z2398,Z2398⟩,⟨(R u121 Z3149 121),Z7067,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z898,Z4314,(R Z7849 u52 52),Z898⟩,⟨(R Z1551 u78 78),(R Z5171 u78 78),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2589,Z6326,Z2589,Z2589⟩,⟨Z3280,(R Z7198 u52 52),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z3564,(R (R Z7367 u35 35) u99 99),(R (R Z192 u72 72) u100 100)⟩,⟨(R u6 Z1114 6),Z4722,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5494,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨Z2834,Z6664,Z2834,Z2834⟩⟩,⟨⟨Z596,Z3829,(R Z7496 u85 85),Z596⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4824 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2239 44),Z5869,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2947 57),(R (R Z6816 u4 4) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z761,Z4064,Z7675,Z761⟩,⟨Z1473,Z5051,Z1473,Z1473⟩,⟨Z2433,Z6173,Z2433,Z2433⟩,⟨Z3192,(R (R Z7103 u52 52) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z932,Z4416,Z932,Z932⟩,⟨(R u91 Z1590 91),Z5214,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2677,Z6377,Z2677,Z2677⟩,⟨Z3301,(R (R Z7229 u35 35) u99 99),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R Z350 u72 72),Z3602,(R Z7398 u85 85),(R Z350 u72 72)⟩,⟨Z1156,(R (R (R Z4757 u8 8) u72 72) u78 78),Z1156,Z1156⟩,⟨(R u104 (R (R Z2060 u72 72) u100 100) 104),Z5587,(R u104 (R (R Z2060 u72 72) u100 100) 104),(R u104 (R (R Z2060 u72 72) u100 100) 104)⟩,⟨Z2868,(R (R (R Z6739 u4 4) u35 35) u99 99),Z2868,Z2868⟩⟩,⟨⟨(R Z642 u5 5),Z3875,Z7552,(R Z642 u5 5)⟩,⟨Z1352,(R (R Z4857 u8 8) u72 72),Z1352,Z1352⟩,⟨(R u101 Z2307 101),(R Z5968 u4 4),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2980 121),(R (R (R (R Z6852 u4 4) u35 35) u52 52) u99 99),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z783,(R Z4156 u78 78),(R Z7719 u52 52),Z783⟩,⟨Z1507,(R Z5091 u78 78),Z1507,Z1507⟩,⟨(R u104 Z2469 104),Z6233,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3209,(R (R Z7142 u35 35) u99 99),Z3209,Z3209⟩⟩,⟨⟨(R u91 Z982 91),Z4520,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1629,Z5318,Z1629,Z1629⟩,⟨(R u37 Z2710 37),(R Z6444 u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3321,Z7278,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,Z7304,(R u65 Z25 65)⟩,⟨Z1031,Z4610,Z1031,Z1031⟩,⟨Z1654,Z5436,Z1654,Z1654⟩,⟨(R Z2776 u38 38),Z6512,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z485 u2 2),Z3727,Z7431,(R Z485 u2 2)⟩,⟨Z1203,(R (R Z4781 u8 8) u72 72),Z1203,Z1203⟩,⟨Z2150,Z5789,Z2150,Z2150⟩,⟨Z2903,(R Z6767 u4 4),Z2903,Z2903⟩⟩,⟨⟨(R u6 Z686 6),(R (R Z3994 u8 8) u72 72),(R (R (R Z7600 u35 35) u85 85) u99 99),(R u6 Z686 6)⟩,⟨(R u91 Z1390 91),(R (R Z4893 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2356,(R Z6022 u4 4),Z2356,Z2356⟩,⟨Z3105,(R (R Z7044 u35 35) u99 99),Z3105,Z3105⟩⟩,⟨⟨(R Z828 u72 72),Z4244,(R (R Z7796 u35 35) u99 99),(R Z828 u72 72)⟩,⟨Z1530,(R Z5132 u78 78),Z1530,Z1530⟩,⟨(R u34 Z2558 34),Z6290,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3268,Z7176,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3509,Z7338,(R u65 Z115 65)⟩,⟨Z1099,Z4670,Z1099,Z1099⟩,⟨(R u101 Z1892 101),Z5477,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2804,(R (R Z6592 u35 35) u99 99),Z2804,Z2804⟩⟩,⟨⟨(R u91 Z546 91),Z3789,Z7476,(R u91 Z546 91)⟩,⟨Z1232,(R (R Z4806 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u44 Z2227 44),Z5813,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2935 121),(R Z6800 u4 4),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z742,(R (R Z4034 u8 8) u72 72),Z7637,Z742⟩,⟨(R u91 Z1424 91),Z4963,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2406,Z6150,Z2406,Z2406⟩,⟨Z3172,Z7079,Z3172,Z3172⟩⟩,⟨⟨Z910,Z4328,Z910,Z910⟩,⟨(R u27 Z1558 27),(R Z5177 u78 78),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2593 u98 98),(R Z6336 u52 52),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3284,Z7209,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),Z3572,(R Z7384 u52 52),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨Z1136,Z4730,Z1136,Z1136⟩,⟨(R u37 Z1972 37),Z5505,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2841,(R Z6676 u52 52),Z2841,Z2841⟩⟩,⟨⟨Z608,Z3840,(R (R Z7503 u35 35) u99 99),Z608⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4840 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 (R u36 Z2243 36) 44),Z5882,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u57 Z2951 57),(R Z6824 u4 4),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z768,Z4080,Z7679,Z768⟩,⟨(R Z1494 u85 85),(R Z5069 u78 78),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2438,Z6185,Z2438,Z2438⟩,⟨Z3197,Z7107,Z3197,Z3197⟩⟩,⟨⟨Z936,Z4442,Z936,Z936⟩,⟨(R u91 Z1597 91),Z5264,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2684,(R Z6402 u85 85),Z2684,Z2684⟩,⟨Z3305,Z7235,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3614,Z7406,(R u1 Z411 1)⟩,⟨Z1170,(R (R (R Z4762 u8 8) u72 72) u78 78),Z1170,Z1170⟩,⟨(R u121 Z2093 121),Z5618,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2886,(R Z6745 u4 4),Z2886,Z2886⟩⟩,⟨⟨(R Z668 u78 78),Z3880,Z7556,(R Z668 u78 78)⟩,⟨Z1356,(R (R Z4870 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u101 Z2316 101),(R (R Z5978 u4 4) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6869 u4 4),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z790,(R Z4168 u78 78),(R Z7727 u52 52),Z790⟩,⟨Z1511,(R Z5096 u78 78),Z1511,Z1511⟩,⟨(R u104 Z2476 104),Z6248,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3219,(R Z7159 u52 52),Z3219,Z3219⟩⟩,⟨⟨Z1000,Z4532,Z1000,Z1000⟩,⟨Z1634,Z5354,Z1634,Z1634⟩,⟨(R u37 Z2719 37),(R (R Z6457 u35 35) u99 99),(R u37 Z2719 37),(R u37 Z2719 37)⟩,⟨Z3341,Z7282,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3449,Z7314,(R u65 Z29 65)⟩,⟨Z1035,Z4620,Z1035,Z1035⟩,⟨Z1658,Z5447,Z1658,Z1658⟩,⟨Z2781,Z6525,Z2781,Z2781⟩⟩,⟨⟨(R Z506 u78 78),Z3745,Z7438,(R Z506 u78 78)⟩,⟨Z1210,(R (R Z4785 u8 8) u72 72),Z1210,Z1210⟩,⟨(R Z2166 u108 108),Z5794,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2915 57),(R (R Z6775 u4 4) u52 52),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z690,(R (R Z4004 u8 8) u72 72),(R (R (R Z7604 u35 35) u85 85) u99 99),Z690⟩,⟨(R u27 Z1395 27),(R (R Z4899 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2378 u78 78),Z6106,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨(R u57 Z3118 57),Z7051,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u1 Z842 1),Z4258,(R Z7837 u52 52),(R u1 Z842 1)⟩,⟨Z1537,(R Z5141 u78 78),Z1537,Z1537⟩,⟨Z2568,(R Z6300 u85 85),Z2568,Z2568⟩,⟨Z3272,Z7185,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3521,Z7342,(R u65 Z126 65)⟩,⟨Z1104,Z4692,Z1104,Z1104⟩,⟨(R u101 Z1896 101),Z5481,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2813,(R (R Z6597 u35 35) u99 99),Z2813,Z2813⟩⟩,⟨⟨(R u91 Z555 91),Z3813,Z7480,(R u91 Z555 91)⟩,⟨Z1242,(R (R Z4812 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u44 (R u36 Z2231 36) 44),Z5820,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u121 Z2939 121),(R Z6805 u4 4),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z752,(R (R Z4042 u8 8) u72 72),(R (R Z7654 u35 35) u99 99),Z752⟩,⟨(R u91 Z1428 91),Z5021,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2415,Z6158,Z2415,Z2415⟩,⟨Z3179,Z7090,Z3179,Z3179⟩⟩,⟨⟨Z920,Z4352,Z920,Z920⟩,⟨(R u27 Z1565 27),(R Z5189 u78 78),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2621,Z6348,Z2621,Z2621⟩,⟨Z3293,(R Z7215 u85 85),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z300,Z3578,Z7389,Z300⟩,⟨(R (R Z1145 u70 70) u85 85),(R (R Z4737 u8 8) u72 72),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5536,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2854,(R Z6694 u52 52),Z2854,Z2854⟩⟩,⟨⟨(R Z615 u108 108),Z3860,Z7516,(R Z615 u108 108)⟩,⟨Z1324,(R (R Z4846 u8 8) u72 72),Z1324,Z1324⟩,⟨(R u37 Z2281 37),Z5910,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2956 57),(R Z6828 u4 4),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z773,Z4100,Z7686,Z773⟩,⟨(R Z1499 u85 85),(R Z5074 u78 78),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2445,(R (R Z6197 u35 35) u99 99),Z2445,Z2445⟩,⟨Z3201,(R Z7114 u52 52),Z3201,Z3201⟩⟩,⟨⟨(R u91 Z964 91),Z4468,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1615,Z5282,Z1615,Z1615⟩,⟨(R Z2694 u100 100),(R Z6425 u85 85),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3309,(R Z7244 u52 52),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z437 65),Z3620,(R Z7411 u85 85),(R u65 Z437 65)⟩,⟨Z1183,(R (R (R Z4767 u8 8) u72 72) u78 78),Z1183,Z1183⟩,⟨(R u121 Z2106 121),Z5677,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2890,(R Z6749 u4 4),Z2890,Z2890⟩⟩,⟨⟨(R u6 Z673 6),Z3884,(R Z7567 u85 85),(R u6 Z673 6)⟩,⟨(R u27 Z1377 27),(R (R Z4874 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2325,(R (R (R Z5994 u4 4) u35 35) u99 99),Z2325,Z2325⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6873 u4 4),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z799 u8 8),(R Z4184 u78 78),(R (R Z7784 u35 35) u99 99),(R Z799 u8 8)⟩,⟨Z1515,(R Z5101 u78 78),Z1515,Z1515⟩,⟨(R u57 Z2490 57),(R (R Z6257 u35 35) u99 99),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3245,(R Z7163 u52 52),Z3245,Z3245⟩⟩,⟨⟨(R (R Z1015 u4 4) u52 52),Z4542,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨Z1641,Z5386,Z1641,Z1641⟩,⟨(R u101 Z2734 101),Z6471,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3376,(R Z7287 u52 52),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),Z3386,Z7293,(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33)⟩,⟨Z1022,Z4552,Z1022,Z1022⟩,⟨Z1646,Z5417,Z1646,Z1646⟩,⟨Z2758,Z6482,Z2758,Z2758⟩⟩,⟨⟨Z459,Z3639,(R Z7420 u85 85),Z459⟩,⟨(R Z1196 u85 85),(R (R Z4772 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u34 Z2122 34),Z5722,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u104 Z2895 104),(R Z6758 u4 4),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u6 Z679 6),(R (R (R Z3978 u8 8) u72 72) u78 78),(R Z7575 u85 85),(R u6 Z679 6)⟩,⟨(R u91 Z1382 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2345,(R Z6009 u4 4),Z2345,Z2345⟩,⟨Z3093,(R (R Z6878 u4 4) u52 52),Z3093,Z3093⟩⟩,⟨⟨Z809,Z4206,(R (R Z7789 u35 35) u99 99),Z809⟩,⟨Z1521,(R Z5113 u78 78),Z1521,Z1521⟩,⟨(R u121 Z2525 121),Z6274,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3260,(R Z7168 u52 52),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,(R (R (R Z7323 u35 35) u85 85) u99 99),(R u65 Z34 65)⟩,⟨(R Z1065 u5 5),Z4640,(R Z1065 u5 5),(R Z1065 u5 5)⟩,⟨(R u37 Z1879 37),Z5460,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2794,(R (R Z6581 u35 35) u99 99),Z2794,Z2794⟩⟩,⟨⟨(R Z511 u78 78),Z3752,(R (R Z7456 u35 35) u99 99),(R Z511 u78 78)⟩,⟨(R Z1222 u8 8),(R (R Z4797 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2217 u99 99) u108 108),Z5801,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u57 Z2928 57),(R (R (R Z6784 u4 4) u35 35) u99 99),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z726,(R (R Z4018 u8 8) u72 72),(R (R Z7623 u52 52) u85 85),Z726⟩,⟨(R u27 Z1400 27),(R Z4912 u78 78),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2388,Z6121,Z2388,Z2388⟩,⟨(R u121 Z3142 121),(R Z7064 u52 52),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z883,Z4304,(R Z7843 u52 52),Z883⟩,⟨Z1548,(R Z5162 u78 78),Z1548,Z1548⟩,⟨Z2582,(R (R Z6314 u35 35) u99 99),Z2582,Z2582⟩,⟨Z3277,Z7191,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3546,(R (R Z7364 u35 35) u99 99),(R (R Z189 u72 72) u100 100)⟩,⟨Z1110,Z4714,Z1110,Z1110⟩,⟨(R u101 Z1902 101),Z5491,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2829,(R Z6657 u52 52),Z2829,Z2829⟩⟩,⟨⟨(R Z586 u4 4),Z3823,(R Z7490 u85 85),(R Z586 u4 4)⟩,⟨(R Z1253 u72 72),(R (R Z4820 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 Z2236 44),Z5864,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2944 121),(R (R Z6813 u4 4) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z758,Z4054,(R (R Z7659 u35 35) u99 99),Z758⟩,⟨Z1467,Z5032,Z1467,Z1467⟩,⟨Z2430,Z6168,Z2430,Z2430⟩,⟨Z3186,(R (R (R Z7098 u35 35) u85 85) u99 99),Z3186,Z3186⟩⟩,⟨⟨Z929,Z4400,Z929,Z929⟩,⟨(R u91 Z1584 91),Z5208,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2646 u99 99),(R (R Z6365 u35 35) u99 99),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3298,(R Z7225 u85 85),Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z345,Z3594,Z7395,Z345⟩,⟨Z1152,(R (R (R Z4753 u8 8) u72 72) u78 78),Z1152,Z1152⟩,⟨(R u104 Z2051 104),Z5582,(R u104 Z2051 104),(R u104 Z2051 104)⟩,⟨Z2859,(R Z6734 u4 4),Z2859,Z2859⟩⟩,⟨⟨Z622,Z3868,(R (R Z7536 u35 35) u99 99),Z622⟩,⟨Z1347,(R (R Z4852 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u37 Z2291 37),(R Z5960 u4 4),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2977 121),(R Z6837 u4 4),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z778,(R Z4124 u78 78),(R (R Z7703 u35 35) u99 99),Z778⟩,⟨Z1504,(R Z5088 u78 78),Z1504,Z1504⟩,⟨(R u104 Z2463 104),Z6225,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3206,(R (R Z7139 u35 35) u99 99),Z3206,Z3206⟩⟩,⟨⟨(R u91 Z977 91),Z4506,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1626,Z5307,Z1626,Z1626⟩,⟨(R Z2699 u100 100),(R Z6438 u85 85),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3315,(R (R Z7262 u35 35) u99 99),Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3415,(R (R Z7298 u35 35) u99 99),(R u65 Z22 65)⟩,⟨Z1028,Z4600,Z1028,Z1028⟩,⟨Z1650,Z5428,Z1650,Z1650⟩,⟨Z2768,Z6489,Z2768,Z2768⟩⟩,⟨⟨Z478,Z3666,Z7428,Z478⟩,⟨(R Z1200 u85 85),(R (R Z4777 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 (R u34 Z2132 34) 44),Z5748,(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,⟨(R u104 Z2899 104),(R Z6762 u4 4),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z683,(R (R Z3988 u8 8) u72 72),(R (R Z7584 u52 52) u85 85),Z683⟩,⟨(R u91 Z1387 91),(R (R Z4890 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2353 u38 38),(R (R Z6015 u4 4) u52 52),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3101 u108 108),(R Z6882 u4 4),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4226,(R (R (R Z7793 u35 35) u52 52) u99 99),(R (R Z824 u72 72) u78 78)⟩,⟨Z1525,(R Z5127 u78 78),Z1525,Z1525⟩,⟨Z2541,Z6285,Z2541,Z2541⟩,⟨Z3265,Z7172,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z88,Z3491,Z7332,Z88⟩,⟨Z1095,Z4662,Z1095,Z1095⟩,⟨(R u101 Z1889 101),Z5474,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2801,(R (R (R Z6587 u35 35) u52 52) u99 99),Z2801,Z2801⟩⟩,⟨⟨(R u27 Z531 27),Z3776,(R (R Z7460 u35 35) u99 99),(R u27 Z531 27)⟩,⟨Z1228,(R (R Z4802 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u44 Z2224 44),Z5809,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2932 121),(R Z6794 u4 4),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z733,(R (R Z4026 u8 8) u72 72),(R (R Z7628 u52 52) u85 85),Z733⟩,⟨(R u91 Z1421 91),Z4955,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2401,Z6145,Z2401,Z2401⟩,⟨(R u121 Z3150 121),Z7070,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z901,Z4316,Z7852,Z901⟩,⟨(R Z1552 u78 78),(R Z5174 u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R Z2590 u98 98),Z6328,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3281,Z7199,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z3566,(R (R Z7368 u35 35) u99 99),(R (R Z193 u72 72) u100 100)⟩,⟨(R u6 Z1115 6),Z4724,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5496,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2836,Z6665,Z2836,Z2836⟩⟩,⟨⟨Z602,Z3830,(R (R Z7497 u52 52) u85 85),Z602⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4825 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 (R u36 Z2240 36) 44),Z5870,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u57 Z2948 57),(R (R Z6817 u4 4) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z763,Z4068,Z7676,Z763⟩,⟨Z1476,(R Z5058 u78 78),Z1476,Z1476⟩,⟨Z2434,Z6177,Z2434,Z2434⟩,⟨Z3193,(R Z7104 u85 85),Z3193,Z3193⟩⟩,⟨⟨Z933,Z4420,Z933,Z933⟩,⟨(R u91 Z1591 91),Z5215,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2678,Z6384,Z2678,Z2678⟩,⟨Z3302,Z7232,Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z352,Z3603,Z7399,Z352⟩,⟨Z1158,(R (R (R Z4759 u8 8) u72 72) u78 78),Z1158,Z1158⟩,⟨(R u104 (R Z2061 u72 72) 104),Z5596,(R u104 (R Z2061 u72 72) 104),(R u104 (R Z2061 u72 72) 104)⟩,⟨Z2874,(R Z6742 u4 4),Z2874,Z2874⟩⟩,⟨⟨(R Z643 u5 5),Z3876,(R Z7553 u52 52),(R Z643 u5 5)⟩,⟨Z1353,(R (R Z4858 u8 8) u72 72),Z1353,Z1353⟩,⟨(R u101 Z2310 101),(R Z5973 u4 4),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2981 121),(R (R (R Z6853 u4 4) u35 35) u99 99),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z784,(R Z4160 u78 78),Z7720,Z784⟩,⟨Z1508,(R Z5093 u78 78),Z1508,Z1508⟩,⟨(R u104 Z2470 104),Z6237,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3210,(R (R Z7143 u35 35) u99 99),Z3210,Z3210⟩⟩,⟨⟨Z985,Z4522,Z985,Z985⟩,⟨Z1630,Z5320,Z1630,Z1630⟩,⟨(R u37 Z2712 37),(R Z6445 u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3326,(R Z7279 u52 52),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3441,Z7305,(R u65 Z26 65)⟩,⟨Z1032,Z4612,Z1032,Z1032⟩,⟨Z1655,Z5441,Z1655,Z1655⟩,⟨(R Z2777 u38 38),Z6513,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z488,Z3733,Z7432,Z488⟩,⟨Z1205,(R (R Z4782 u8 8) u72 72),Z1205,Z1205⟩,⟨Z2162,Z5790,Z2162,Z2162⟩,⟨(R u104 Z2904 104),(R (R (R Z6770 u4 4) u35 35) u99 99),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z687,(R (R Z3996 u8 8) u72 72),(R (R (R (R Z7601 u35 35) u52 52) u85 85) u99 99),Z687⟩,⟨(R u91 Z1391 91),(R (R Z4895 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2367,(R Z6023 u4 4),Z2367,Z2367⟩,⟨(R u57 Z3106 57),Z7047,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4246,(R Z7833 u52 52),(R (R Z829 u72 72) u78 78)⟩,⟨Z1531,(R Z5135 u78 78),Z1531,Z1531⟩,⟨(R u34 Z2560 34),Z6293,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3269,Z7177,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3512,(R Z7339 u52 52),(R u65 Z116 65)⟩,⟨(R u6 Z1101 6),Z4680,(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨(R u101 Z1893 101),Z5478,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2805,(R (R Z6593 u35 35) u99 99),Z2805,Z2805⟩⟩,⟨⟨(R u91 Z548 91),Z3792,Z7477,(R u91 Z548 91)⟩,⟨Z1234,(R (R Z4809 u8 8) u72 72),Z1234,Z1234⟩,⟨(R u44 (R u36 Z2228 36) 44),Z5814,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u121 Z2936 121),(R Z6801 u4 4),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z747,(R (R Z4036 u8 8) u72 72),Z7638,Z747⟩,⟨(R u91 Z1425 91),Z4964,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2411,(R Z6153 u52 52),Z2411,Z2411⟩,⟨Z3173,Z7080,Z3173,Z3173⟩⟩,⟨⟨Z911,Z4336,Z911,Z911⟩,⟨(R u27 Z1559 27),(R Z5179 u78 78),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2594,Z6340,Z2594,Z2594⟩,⟨Z3288,Z7210,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),Z3574,Z7385,(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨Z1139,Z4732,Z1139,Z1139⟩,⟨(R u37 Z1973 37),Z5506,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2847,Z6684,Z2847,Z2847⟩⟩,⟨⟨Z612,Z3854,Z7506,Z612⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4842 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2246 44),Z5894,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u57 Z2952 57),(R (R Z6825 u4 4) u52 52),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z770,Z4088,Z7680,Z770⟩,⟨(R Z1495 u85 85),(R Z5070 u78 78),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2439,Z6188,Z2439,Z2439⟩,⟨Z3198,(R (R Z7109 u35 35) u99 99),Z3198,Z3198⟩⟩,⟨⟨(R u27 Z941 27),Z4448,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1598 91),Z5277,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2686,(R Z6405 u85 85),Z2686,Z2686⟩,⟨Z3306,Z7236,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z415 1),Z3615,(R Z7407 u52 52),(R u1 Z415 1)⟩,⟨Z1180,(R (R (R Z4764 u8 8) u72 72) u78 78),Z1180,Z1180⟩,⟨(R u121 Z2096 121),Z5661,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2887,(R Z6746 u4 4),Z2887,Z2887⟩⟩,⟨⟨(R Z669 u78 78),Z3881,Z7559,(R Z669 u78 78)⟩,⟨Z1357,(R (R Z4871 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u101 Z2317 101),(R Z5981 u4 4),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6870 u4 4) u52 52),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z793,(R Z4176 u78 78),(R Z7728 u52 52),Z793⟩,⟨Z1512,(R Z5098 u78 78),Z1512,Z1512⟩,⟨Z2477,Z6249,Z2477,Z2477⟩,⟨Z3221,Z7160,Z3221,Z3221⟩⟩,⟨⟨(R Z1011 u52 52),Z4536,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1635,Z5382,Z1635,Z1635⟩,⟨(R u37 Z2720 37),(R (R Z6458 u35 35) u99 99),(R u37 Z2720 37),(R u37 Z2720 37)⟩,⟨Z3372,(R Z7283 u52 52),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3456,Z7315,(R u65 Z30 65)⟩,⟨Z1036,Z4622,Z1036,Z1036⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5452,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2784,(R (R Z6577 u35 35) u99 99),Z2784,Z2784⟩⟩,⟨⟨(R Z507 u78 78),Z3746,(R Z7440 u52 52),(R Z507 u78 78)⟩,⟨Z1212,(R (R Z4787 u8 8) u72 72),Z1212,Z1212⟩,⟨(R (R Z2167 u98 98) u108 108),Z5795,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2918 57),(R Z6776 u4 4),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u6 Z691 6),(R (R Z4006 u8 8) u72 72),(R Z7618 u85 85),(R u6 Z691 6)⟩,⟨(R u27 Z1396 27),(R (R Z4901 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2379 u78 78),Z6109,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨(R u121 Z3132 121),Z7052,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4270,(R Z7838 u52 52),(R u65 Z859 65)⟩,⟨Z1539,(R Z5144 u78 78),Z1539,Z1539⟩,⟨Z2571,Z6301,Z2571,Z2571⟩,⟨Z3273,Z7187,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3524,Z7347,(R Z139 u99 99)⟩,⟨(R u6 Z1105 6),Z4700,(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨(R u101 Z1897 101),Z5482,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2815,(R (R Z6598 u35 35) u99 99),Z2815,Z2815⟩⟩,⟨⟨(R u91 Z557 91),Z3816,(R Z7483 u52 52),(R u91 Z557 91)⟩,⟨Z1245,(R (R Z4814 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u44 (R u36 Z2232 36) 44),Z5822,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 Z2940 121),(R (R Z6806 u4 4) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z753,(R (R Z4044 u8 8) u72 72),(R (R Z7655 u35 35) u99 99),Z753⟩,⟨(R u91 Z1429 91),Z5022,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2418,Z6162,Z2418,Z2418⟩,⟨Z3180,(R Z7091 u52 52),Z3180,Z3180⟩⟩,⟨⟨Z921,Z4368,Z921,Z921⟩,⟨(R u27 Z1566 27),(R Z5190 u78 78),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2627,(R Z6349 u85 85),Z2627,Z2627⟩,⟨Z3294,(R (R (R Z7218 u35 35) u85 85) u99 99),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z3579,Z7390,(R (R Z321 u5 5) u8 8)⟩,⟨(R (R Z1146 u70 70) u85 85),(R (R Z4740 u8 8) u72 72),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5555,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2855,(R Z6696 u52 52),Z2855,Z2855⟩⟩,⟨⟨(R Z616 u108 108),Z3861,Z7519,(R Z616 u108 108)⟩,⟨Z1329,(R (R Z4847 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u37 Z2284 37),(R (R Z5918 u35 35) u99 99),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2973 121),(R (R (R Z6830 u4 4) u35 35) u99 99),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z774,Z4108,(R (R Z7699 u35 35) u99 99),Z774⟩,⟨Z1500,(R Z5077 u78 78),Z1500,Z1500⟩,⟨(R u44 Z2447 44),(R (R Z6199 u35 35) u99 99),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3202,Z7115,Z3202,Z3202⟩⟩,⟨⟨(R u91 Z967 91),Z4470,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1620,Z5283,Z1620,Z1620⟩,⟨Z2695,(R Z6429 u85 85),Z2695,Z2695⟩,⟨Z3310,Z7246,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z441 65),Z3632,(R Z7412 u85 85),(R u65 Z441 65)⟩,⟨Z1184,(R (R Z4768 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u121 Z2109 121),Z5678,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u104 Z2891 104),(R Z6750 u4 4),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z674,Z3886,(R (R (R Z7569 u35 35) u85 85) u99 99),Z674⟩,⟨(R u91 Z1378 91),(R (R Z4875 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2329,(R (R (R Z5995 u4 4) u35 35) u99 99),Z2329,Z2329⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6874 u4 4) u52 52),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z800,Z4194,(R (R Z7785 u35 35) u99 99),Z800⟩,⟨Z1516,(R Z5103 u78 78),Z1516,Z1516⟩,⟨(R u57 Z2499 57),(R (R Z6258 u35 35) u99 99),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3247,Z7164,Z3247,Z3247⟩⟩,⟨⟨Z1016,Z4544,Z1016,Z1016⟩,⟨Z1642,Z5387,Z1642,Z1642⟩,⟨(R u101 Z2738 101),Z6472,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3378,(R Z7288 u52 52),Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30286 ok30286)
