import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s32457 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195163) (lf 57349) (lf 57349)) (node (lf 828759099802173576) (lf 1135033563021803622) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 57729796874249) (lf 9150620994035402981440) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117020815994978472) (lf 127558113624156) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 92919001325703) (lf 3539285) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318524526761) (lf 109962706092076) (lf 97318524526761) (lf 97318524526761)) (node (lf 12544200348022960848916) (lf 8707854069482969071624) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7315529777) (lf 130855037943876) (lf 7315529777) (lf 7315529777))) (node (node (lf 7822122132367603810436) (lf 13087604776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35738222026781) (lf 7084252369413516525592) (lf 35738222026781) (lf 35738222026781)) (node (lf 1008927827197329564) (lf 7305577264003856629774) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 16980599019)) (node (node (lf 103364630315148) (lf 1144021519011135528) (lf 103364630315148) (lf 103364630315148)) (node (lf 9371810785588751483038) (lf 9150485866255372320796) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108474425541) (lf 8117450179329202356244) (lf 128108474425541) (lf 128108474425541)) (lf 70927023841345))) (node (node (node (lf 1138823) (lf 3309867) (lf 1138823) (lf 1138823)) (node (lf 7315267629) (lf 138548666662936) (lf 7315267629) (lf 7315267629)) (node (lf 1044949476249731208) (lf 7231763262812585050120) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315742765) (lf 8560172052492199690288) (lf 7315742765) (lf 7315742765))) (node (node (lf 147337511018500) (lf 3514795) (lf 147337511018500) (lf 147337511018500)) (node (lf 134153036562613) (lf 125356405981236) (lf 134153036562613) (lf 134153036562613)) (node (lf 1098999269653250196) (lf 6493920523659648335884) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007267) (lf 8707800060372300988486) (lf 2007267) (lf 2007267))) (node (node (lf 14429708439) (lf 15033983072) (lf 14429708439) (lf 14429708439)) (node (lf 68723570810909) (lf 7822284261949826400280) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025162911) (lf 7231916388498450808846) (lf 123710025162911) (lf 123710025162911)) (lf 114852675792889672658288700)) (node (node (lf 122058542669974) (lf 1144021519413788718) (lf 122058542669974) (lf 122058542669974)) (node (lf 869299194305118384) (lf 9372080982320913285148) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13208364209916567371814) (lf 140747421515796) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 8657838145))) (node (node (node (lf 4630618117) (lf 3195197) (lf 4630618117) (lf 4630618117)) (node (lf 129754989961356) (lf 139648446742556) (lf 129754989961356) (lf 129754989961356)) (node (lf 5436465167) (lf 122054918258696) (lf 5436465167) (lf 5436465167)) (node (lf 1957999) (lf 8560289146082511536176) (lf 1957999) (lf 1957999))) (node (node (lf 95667109314694) (lf 3482023) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362543157) (lf 125357211287616) (lf 4362543157) (lf 4362543157)) (node (lf 8255152219) (lf 130851279847436) (lf 8255152219) (lf 8255152219)) (node (lf 7852433461) (lf 127557308317776) (lf 7852433461) (lf 7852433461))) (node (node (lf 101165338624136) (lf 1135014318682636312) (lf 101165338624136) (lf 101165338624136)) (node (lf 139101174472877) (lf 7084306414808068325404) (lf 139101174472877) (lf 139101174472877)) (node (lf 8657838175) (lf 8191246159524894654478) (lf 8657838175) (lf 8657838175)) (lf 139104664527037)) (node (node (lf 319523) (lf 1144021520219095098) (lf 319523) (lf 319523)) (node (lf 11953868501719538221060) (lf 8486403086197690269736) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7047274597) (lf 108864268189756) (lf 7047274597) (lf 7047274597)) (lf 1157563659344150720))) (node (node (node (lf 9597689991) (lf 3342663) (lf 9597689991) (lf 9597689991)) (node (lf 855780697969049742) (lf 98967321215016) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6107603027) (lf 8560172030501967134728) (lf 6107603027) (lf 6107603027)) (node (lf 1144045712696983726) (lf 140750105870396) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46732801187861) (lf 3391869) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711688377) (lf 138552827412566) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441861204) (lf 8707800028486463782924) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1693419988130267192) (lf 129757942218856) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 4093878285) (lf 837756401438113822) (lf 4093878285) (lf 4093878285)) (node (lf 4228341807) (lf 9371720694350722990108) (lf 4228341807) (lf 4228341807)) (node (lf 15504023779) (lf 1212436) (lf 15504023779) (lf 15504023779)) (lf 141304358985919)) (node (node (lf 15503515783) (lf 1117009268907638868) (lf 15503515783) (lf 15503515783)) (node (lf 127007083520135) (lf 9298113870836938735660) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047028777) (lf 129755660517446) (lf 7047028777) (lf 7047028777)) (lf 3260685)))) (node (node (node (node (lf 155655) (lf 3326235) (lf 155655) (lf 155655)) (node (lf 8560118009301034123400) (lf 1144050657881211000) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035271) (lf 9150611991234194735176) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960547) (lf 129757271130206) (lf 7449960547) (lf 7449960547))) (node (node (lf 110512261111941) (lf 3473751) (lf 110512261111941) (lf 110512261111941)) (node (lf 864788446912544936) (lf 126455380754476) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 121510330785989) (lf 8707863076682223829000) (lf 121510330785989) (lf 121510330785989)) (node (lf 8657707057) (lf 9445723865418042146884) (lf 8657707057) (lf 8657707057))) (node (node (lf 7822230220957885309060) (lf 13087653934) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 68723570860085) (lf 8412471985918548705304) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 96766553096206) (lf 1826911) (lf 1826911)) (lf 17114816731)) (node (node (lf 990895282651824268) (lf 1008913530458210348) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 70922862567473) (lf 8265105201110486532124) (lf 70922862567473) (lf 70922862567473)) (node (lf 134705812644037) (lf 7674737328758622568468) (lf 134705812644037) (lf 134705812644037)) (lf 8658083937))) (node (node (node (lf 1204363) (lf 3309873) (lf 1204363) (lf 1204363)) (node (lf 33538393350157) (lf 94568469331996) (lf 33538393350157) (lf 33538393350157)) (node (lf 876611) (lf 81372987424776) (lf 876611) (lf 876611)) (node (lf 8389500973) (lf 108863462883376) (lf 8389500973) (lf 8389500973))) (node (node (lf 774704907278172292) (lf 3457381) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 466983) (lf 139650057355316) (lf 466983) (lf 466983)) (node (lf 1540278906820018198) (lf 8117234002149041668108) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 1859795) (lf 127556637229126) (lf 1859795) (lf 1859795))) (node (node (lf 1677910025) (lf 16644137080) (lf 1677910025) (lf 1677910025)) (node (lf 106115557187765) (lf 9150620972045170425880) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202699579551) (lf 103363622961166) (lf 140202699579551) (lf 140202699579551)) (lf 141304224768221)) (node (node (lf 6509813789) (lf 954862086377865268) (lf 6509813789) (lf 6509813789)) (node (lf 1153027620231119024) (lf 8412580075608140677150) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 128108608643239) (lf 9445732846229017837588) (lf 128108608643239) (lf 128108608643239)) (lf 141304358969569))) (node (node (node (lf 13221568645) (lf 3408193) (lf 13221568645) (lf 13221568645)) (node (lf 61026184060943) (lf 98966650126366) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449862223) (lf 140746616209416) (lf 7449862223) (lf 7449862223)) (node (lf 8523735143) (lf 107764756545596) (lf 8523735143) (lf 8523735143))) (node (node (lf 172051) (lf 3506547) (lf 172051) (lf 172051)) (node (lf 4362543145) (lf 139650862661696) (lf 4362543145) (lf 4362543145)) (node (lf 14967087323) (lf 8707655913298387664908) (lf 14967087323) (lf 14967087323)) (node (lf 16712114357) (lf 8781650092559614853200) (lf 16712114357) (lf 16712114357))) (node (node (lf 1270046982769180690) (lf 878296495806578716) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 139100905971869) (lf 9371702679952213475356) (lf 139100905971869) (lf 139100905971869)) (node (lf 8657838161) (lf 127552879132686) (lf 8657838161) (lf 8657838161)) (lf 9445872513900345131196)) (node (node (lf 1368103) (lf 1008911878976176192) (lf 1368103) (lf 1368103)) (node (lf 1026937276696404162) (lf 9150620980841263448104) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274569) (lf 130854501072956) (lf 7047274569) (lf 7047274569)) (lf 3326211))) (node (node (node (lf 10134610055) (lf 3260747) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959783715618958) (lf 116559507521576) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916691) (lf 108860778528776) (lf 14295916691) (lf 14295916691)) (node (lf 7449976881) (lf 8191246189211708604484) (lf 7449976881) (lf 7449976881))) (node (node (lf 86321931657363) (lf 3539325) (lf 86321931657363) (lf 86321931657363)) (node (lf 9150449853405299277976) (lf 139653010145376) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492374438441811996) (lf 129751768203276) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1153058410180968632) (lf 140753327095916) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 4093878293) (lf 1116979578335592478) (lf 4093878293) (lf 4093878293)) (node (lf 8523341871) (lf 7084360458003596869660) (lf 8523341871) (lf 8523341871)) (node (lf 15504007331) (lf 129752305074196) (lf 15504007331) (lf 15504007331)) (lf 140204578824415)) (node (node (lf 57727649128457) (lf 1135024766928781398) (lf 57727649128457) (lf 57727649128457)) (node (lf 1035937878814244998) (lf 9150620983040286703660) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108608659625) (lf 122059750096976) (lf 128108608659625) (lf 128108608659625)) (lf 3211535)))) (node (node (node (node (lf 548883) (lf 3326241) (lf 548883) (lf 548883)) (node (lf 7181131821) (lf 92369177608216) (lf 7181131821) (lf 7181131821)) (node (lf 114912455598217) (lf 9298194966416557129828) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726115) (lf 140753327095916) (lf 15906726115) (lf 15906726115))) (node (node (lf 900812293645844612) (lf 3277149) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 105564995944616) (lf 98967723868206) (lf 105564995944616) (lf 105564995944616)) (node (lf 121510330671253) (lf 9445777875628221857800) (lf 121510330671253) (lf 121510330671253)) (node (lf 13577380158383141290032) (lf 8707908145663846449220) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 5838725143) (lf 13087752250) (lf 5838725143) (lf 5838725143)) (node (lf 35738221977645) (lf 6641602569237720039448) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825364418591) (lf 114358739402766) (lf 69825364418591) (lf 69825364418591)) (lf 9372081034554964132026)) (node (node (lf 2080563215) (lf 1135014320024813612) (lf 2080563215) (lf 2080563215)) (node (lf 96718788228421268288241712) (lf 8486529180390187106332) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1062977070778040516) (lf 8781541973183208931348) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 70926889590881))) (node (node (node (lf 1597587) (lf 3473717) (lf 1597587) (lf 1597587)) (node (lf 103915728511117) (lf 105563585773596) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925315) (lf 8781316786604770230280) (lf 1925315) (lf 1925315)) (node (lf 130307900350637) (lf 122057602613296) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1171471) (lf 3424615) (lf 1171471) (lf 1171471)) (node (lf 1564857) (lf 126456320278586) (lf 1564857) (lf 1564857)) (node (lf 122060220809414) (lf 96766418878476) (lf 122060220809414) (lf 122060220809414)) (node (lf 8121131109) (lf 8707863110767084290118) (lf 8121131109) (lf 8121131109))) (node (node (lf 10330428896601853558792) (lf 17046790270) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139100906021045) (lf 6198817663272125448220) (lf 139100906021045) (lf 139100906021045)) (node (lf 1144037465621446814) (lf 107761669537806) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 139105067049149)) (node (node (lf 4362313753) (lf 1135014320561684532) (lf 4362313753) (lf 4362313753)) (node (lf 581699) (lf 7084360464600666636328) (lf 581699) (lf 581699)) (node (lf 131407143526599) (lf 108863462883376) (lf 131407143526599) (lf 131407143526599)) (lf 141304224751809))) (node (node (node (lf 882786900221427845) (lf 3178821) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 91277957943850287122137102) (lf 117658348077086) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510223433) (lf 103363220307976) (lf 6510223433) (lf 6510223433)) (node (lf 69826438291503) (lf 108864268189756) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161191059) (lf 3424633) (lf 14161191059) (lf 14161191059)) (node (lf 8120639529) (lf 138551887888456) (lf 8120639529) (lf 8120639529)) (node (lf 16846151899) (lf 8781496932788888633356) (lf 16846151899) (lf 16846151899)) (node (lf 16443547861) (lf 127558113624156) (lf 16443547861) (lf 16443547861))) (node (node (lf 1270064576834289682) (lf 864776899690758172) (lf 1270064576834289682) (lf 1270064576834289682)) (node (lf 9298023808194401632412) (lf 7084324429206577840156) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 141302345490641) (lf 8707854072781503954958) (lf 141302345490641) (lf 141302345490641)) (lf 9445872510601273245884)) (node (node (lf 11342766243) (lf 1116998270033264704) (lf 11342766243) (lf 11342766243)) (node (lf 1026937276495052932) (lf 7084360466799689891884) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121032805) (lf 120959433146436) (lf 8121032805) (lf 8121032805)) (lf 3178761))) (node (node (node (lf 13356032135) (lf 3211601) (lf 13356032135) (lf 13356032135)) (node (lf 3288719405) (lf 126455112319016) (lf 3288719405) (lf 3288719405)) (node (lf 8043744303020015894674) (lf 8560226073697495678984) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8657952849) (lf 8117504248913009967172) (lf 8657952849) (lf 8657952849))) (node (node (lf 117110136283283) (lf 3441023) (lf 117110136283283) (lf 117110136283283)) (node (lf 12752224443) (lf 136354877866086) (lf 12752224443) (lf 12752224443)) (node (lf 139103053766869) (lf 8781641047976964751372) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056315) (lf 8781695135152958406748) (lf 2056315) (lf 2056315))) (node (node (lf 6241624093) (lf 878300894658461736) (lf 6241624093) (lf 6241624093)) (node (lf 12953575583) (lf 7822257242551085383708) (lf 12953575583) (lf 12953575583)) (node (lf 59930162520133) (lf 96766955749396) (lf 59930162520133) (lf 59930162520133)) (lf 1153061709118554302)) (node (node (lf 10920940896786848227336) (lf 1135030264486920288) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 57729259987013) (lf 9298023803242437673012) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899593) (lf 140751448047696) (lf 136904835899593) (lf 136904835899593)) (lf 3178773)))) (node (node (node (node (lf 1138821) (lf 3457321) (lf 1138821) (lf 1138821)) (node (lf 1342130966965354530) (lf 105563317338136) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 936859236700815496) (lf 8117197971152999383048) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1126030764565946594) (lf 7305793455477668479024) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1155211) (lf 3277151) (lf 1155211) (lf 1155211)) (node (lf 1387172460663054356) (lf 102266661453876) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 990909030104334484) (lf 78074720927756) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007715) (lf 9445795923012080205892) (lf 1007715) (lf 1007715))) (node (node (lf 14429659287) (lf 14228217940) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311917) (lf 7084360455804573614104) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025195735) (lf 127552879132686) (lf 123710025195735) (lf 123710025195735)) (lf 70926889361469)) (node (node (lf 122606218043535) (lf 954870335063883822) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557171377) (lf 9150620974244193681436) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892455) (lf 122055723565076) (lf 1892455) (lf 1892455)) (lf 70926889394241))) (node (node (node (lf 872488965) (lf 3424567) (lf 872488965) (lf 872488965)) (node (lf 103365905588364) (lf 125354795368476) (lf 103365905588364) (lf 103365905588364)) (node (lf 128657491771530) (lf 108860778528776) (lf 128657491771530) (lf 128657491771530)) (node (lf 130307833233580) (lf 140749300564016) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1216014783430770703) (lf 3285391) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1564823) (lf 109964048269376) (lf 1564823) (lf 1564823)) (node (lf 999917328870719638) (lf 114358605185036) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389566549) (lf 8781695123058330501190) (lf 8389566549) (lf 8389566549))) (node (node (lf 84122707067016) (lf 878294296514854936) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115557138605) (lf 9371657643955939688476) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010329693) (lf 8781532962685419290638) (lf 70925010329693) (lf 70925010329693)) (lf 141304224653533)) (node (node (lf 1297071879068287000) (lf 954870335869190202) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1859779) (lf 7379562412976084877352) (lf 1859779) (lf 1859779)) (node (lf 1044962122311188646) (lf 122057602613296) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 1157564759124410560))) (node (node (node (lf 2617319431) (lf 3342661) (lf 2617319431) (lf 2617319431)) (node (lf 131404458762415) (lf 138549069316126) (lf 131404458762415) (lf 131404458762415)) (node (lf 1712328) (lf 8707709954294892953608) (lf 1712328) (lf 1712328)) (node (lf 139654017663206) (lf 122058407919676) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 46730922074131) (lf 3539321) (lf 46730922074131) (lf 46730922074131)) (node (lf 12416622745) (lf 136353669906516) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057749) (lf 8560172032700990390284) (lf 68725987057749) (lf 68725987057749)) (node (lf 2039929) (lf 127558247841886) (lf 2039929) (lf 2039929))) (node (node (lf 499741) (lf 1008913529384468508) (lf 499741) (lf 499741)) (node (lf 4362592315) (lf 8412490002516081475612) (lf 4362592315) (lf 4362592315)) (node (lf 140752589668560) (lf 96766955749396) (lf 140752589668560) (lf 140752589668560)) (lf 14093889002893577273406)) (node (node (lf 11745419427) (lf 1144021520621748288) (lf 11745419427) (lf 11745419427)) (node (lf 98531217785703672605851654) (lf 9298023798844391161900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738601) (lf 140750642741316) (lf 66527500738601) (lf 66527500738601)) (lf 3326217))) (node (node (node (lf 9740205143286557491204) (lf 3375445) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3288703017) (lf 95669054717996) (lf 3288703017) (lf 3288703017)) (node (lf 64327672045637) (lf 129751499767816) (lf 64327672045637) (lf 64327672045637)) (node (lf 7315726417) (lf 120959433146436) (lf 7315726417) (lf 7315726417))) (node (node (lf 99516071190661) (lf 10470121500) (lf 99516071190661) (lf 99516071190661)) (node (lf 16778772667) (lf 139654889193596) (lf 16778772667) (lf 16778772667)) (node (lf 123709890928797) (lf 8781695091172493295628) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523833451) (lf 9445777922907221852254) (lf 8523833451) (lf 8523833451))) (node (node (lf 103914386137229) (lf 1026927928699289640) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325179) (lf 9371783744745506291740) (lf 17114325179) (lf 17114325179)) (node (lf 13134604257418583777378) (lf 103364025614356) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 2105473)) (node (node (lf 101716705222793) (lf 1117018065000661092) (lf 101716705222793) (lf 101716705222793)) (node (lf 57729259986953) (lf 9298059838636526469184) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129425608) (lf 1933420) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3326229))))) (node (node (node (node (node (lf 155653) (lf 3244315) (lf 155653) (lf 155653)) (node (lf 1044936280432255142) (lf 1144040762276560998) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 114912455614661) (lf 9298276011418640646208) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925227) (lf 129757136912476) (lf 1925227) (lf 1925227))) (node (node (lf 110511187370119) (lf 3359063) (lf 110511187370119) (lf 110511187370119)) (node (lf 106114751783085) (lf 116559775957036) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308438262509879316) (lf 8781641045777941495816) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8657903697) (lf 140750642741316) (lf 8657903697) (lf 8657903697))) (node (node (lf 7822230220957885309074) (lf 11543863340) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 68723839311931) (lf 7822122132363240767512) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266232520860) (lf 81373390077966) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 16980599003)) (node (node (lf 120956816359564) (lf 783720902490964012) (lf 120956816359564) (lf 120956816359564)) (node (lf 1581121) (lf 8412670146501176623132) (lf 1581121) (lf 1581121)) (node (lf 130307497681093) (lf 8707745989688981749780) (lf 130307497681093) (lf 130307497681093)) (lf 8658083961))) (node (node (node (lf 1204359) (lf 3326251) (lf 1204359) (lf 1204359)) (node (lf 4094009357) (lf 139648178307096) (lf 4094009357) (lf 4094009357)) (node (lf 745551) (lf 78074452492296) (lf 745551) (lf 745551)) (node (lf 68726792478821) (lf 8707746005082144538672) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 147337511141389) (lf 3375461) (lf 147337511141389) (lf 147337511141389)) (node (lf 1098981675520925844) (lf 126455917625396) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1761367) (lf 6936642381429482881036) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 8781587036667273412678) (lf 2007251) (lf 2007251))) (node (node (lf 14429642887) (lf 15302418532) (lf 14429642887) (lf 14429642887)) (node (lf 68723570745373) (lf 9298023787849274884120) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202833862815) (lf 7674638246268285353998) (lf 140202833862815) (lf 140202833862815)) (lf 114852675792889672121417788)) (node (node (lf 122058542669966) (lf 878304193998700596) (lf 122058542669966) (lf 122058542669966)) (node (lf 9445602264933595545776) (lf 8412526032412612132894) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13208364209916567142438) (lf 8560280123490093989908) (lf 13208364209916567142438) (lf 13208364209916567142438)) (lf 141304359002361))) (node (node (node (lf 4630683653) (lf 3309885) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 92369580261406) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 127552476479496) (lf 6375989319) (lf 6375989319)) (node (lf 7449960551) (lf 8781650074967428808752) (lf 7449960551) (lf 7449960551))) (node (node (lf 95668115988618) (lf 3359091) (lf 95668115988618) (lf 95668115988618)) (node (lf 3825639465) (lf 126456722931776) (lf 3825639465) (lf 3825639465)) (node (lf 761947) (lf 140746884644876) (lf 761947) (lf 761947)) (node (lf 16980582645) (lf 129756331606096) (lf 16980582645) (lf 16980582645))) (node (node (lf 3959676957) (lf 711654512359882780) (lf 3959676957) (lf 3959676957)) (node (lf 139101174472861) (lf 8486258964412544385052) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010313297) (lf 114358739402766) (lf 70925010313297) (lf 70925010313297)) (lf 139104664395965)) (node (node (lf 811043) (lf 900827140743299136) (lf 811043) (lf 811043)) (node (lf 11953940559313576148996) (lf 9150485872852442087464) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500755045) (lf 1540156) (lf 66527500755045) (lf 66527500755045)) (lf 3162371))) (node (node (node (lf 10134560903) (lf 3162443) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176731410598) (lf 102265856147496) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6107619411) (lf 8707745983091911983112) (lf 6107619411) (lf 6107619411)) (node (lf 7449976937) (lf 8560280145480326545468) (lf 7449976937) (lf 7449976937))) (node (node (lf 83417800140907063963435012) (lf 3416479) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416524441) (lf 139652339056726) (lf 12416524441) (lf 12416524441)) (node (lf 12839366271999406669852) (lf 120955675049996) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141303956283625) (lf 130857453863016) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6241361933) (lf 864777999202385950) (lf 6241361933) (lf 6241361933)) (node (lf 4228341791) (lf 9150368772665060474908) (lf 4228341791) (lf 4228341791)) (node (lf 15772459235) (lf 120956211920916) (lf 15772459235) (lf 15772459235)) (lf 141304358887647)) (node (node (lf 1384489) (lf 1135023667417153620) (lf 1384489) (lf 1384489)) (node (lf 127008023044231) (lf 9298167914032467279916) (lf 127008023044231) (lf 127008023044231)) (node (lf 66527500509225) (lf 140750776959046) (lf 66527500509225) (lf 66527500509225)) (lf 3293453)))) (node (node (node (node (lf 286727) (lf 3178785) (lf 286727) (lf 286727)) (node (lf 1044936280432255112) (lf 1144052856904466556) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 114912455614601) (lf 9150620998433449492552) (lf 114912455614601) (lf 114912455614601)) (node (lf 8255299691) (lf 129757942218856) (lf 8255299691) (lf 8255299691))) (node (node (lf 110512261243017) (lf 3490135) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318457409704) (lf 136350985551916) (lf 97318457409704) (lf 97318457409704)) (node (lf 121510330785941) (lf 9445732839631948070920) (lf 121510330785941) (lf 121510330785941)) (node (lf 13577380159482921549904) (lf 8560289157077627813956) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 1237015) (lf 12080734260) (lf 1237015) (lf 1237015)) (node (lf 33539064438813) (lf 8486258962213521129496) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825498701911) (lf 103363622961166) (lf 69825498701911) (lf 69825498701911)) (lf 17114816699)) (node (node (lf 1302559) (lf 1026927928967725100) (lf 1302559) (lf 1302559)) (node (lf 8657575997) (lf 9371909845535072895004) (lf 8657575997) (lf 8657575997)) (node (lf 134706081079493) (lf 108861583835156) (lf 134706081079493) (lf 134706081079493)) (lf 8658083905))) (node (node (node (lf 1335435) (lf 3375413) (lf 1335435) (lf 1335435)) (node (lf 59927477755949) (lf 95667980976156) (lf 59927477755949) (lf 59927477755949)) (node (lf 876635) (lf 6936642379230459625480) (lf 876635) (lf 876635)) (node (lf 68726792429613) (lf 114361021104176) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 85771370446980) (lf 3539301) (lf 85771370446980) (lf 85771370446980)) (node (lf 516135) (lf 105565599039546) (lf 516135) (lf 516135)) (node (lf 122609976631495) (lf 8191020978444014092300) (lf 122609976631495) (lf 122609976631495)) (node (lf 137455329886418) (lf 129755660517446) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 1677893641) (lf 16644595832) (lf 1677893641) (lf 1677893641)) (node (lf 106115557187757) (lf 9298275989428408090648) (lf 106115557187757) (lf 106115557187757)) (node (lf 1144037465621479638) (lf 8117414147233648443406) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141304224768189)) (node (node (lf 4362330137) (lf 1008913530995081268) (lf 4362330137) (lf 4362330137)) (node (lf 1153027620096901296) (lf 9298185920734395400222) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 131407277777095) (lf 8781713109969049321492) (lf 131407277777095) (lf 131407277777095)) (lf 141304358969537))) (node (node (node (lf 10000375941) (lf 3440961) (lf 10000375941) (lf 10000375941)) (node (lf 7449600047) (lf 102265185058846) (lf 7449600047) (lf 7449600047)) (node (lf 6375989263) (lf 96766150443016) (lf 6375989263) (lf 6375989263)) (node (lf 7449927727) (lf 8117450201319434911804) (lf 7449927727) (lf 7449927727))) (node (node (lf 188435) (lf 3252619) (lf 188435) (lf 188435)) (node (lf 4362543129) (lf 125357748158536) (lf 4362543129) (lf 4362543129)) (node (lf 14832853203) (lf 103363488743436) (lf 14832853203) (lf 14832853203)) (node (lf 16980549861) (lf 8707908152260916215888) (lf 16980549861) (lf 16980549861))) (node (node (lf 1270064574955225106) (lf 810733704162213916) (lf 1270064574955225106) (lf 1270064574955225106)) (node (lf 139100905906333) (lf 6420241642551826022428) (lf 139100905906333) (lf 139100905906333)) (node (lf 12987084341976450695248) (lf 129751902421006) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 9445872513900345000124)) (node (node (lf 3154452519) (lf 1008913531800387648) (lf 3154452519) (lf 3154452519)) (node (lf 954873085387358340) (lf 9298194933431208296488) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047274537) (lf 108864805060676) (lf 7047274537) (lf 7047274537)) (lf 3514795))) (node (node (node (lf 11208351879) (lf 3293515) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 117659019165736) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698602707) (lf 8560181037701221892104) (lf 14698602707) (lf 14698602707)) (node (lf 8657952873) (lf 8560181070686570725444) (lf 8657952873) (lf 8657952873))) (node (node (lf 99516071190675) (lf 3359103) (lf 99516071190675) (lf 99516071190675)) (node (lf 1531963) (lf 136354743648356) (lf 1531963) (lf 1531963)) (node (lf 123709890978005) (lf 130851279847436) (lf 123709890978005) (lf 123709890978005)) (node (lf 140754200461496) (lf 140753461313646) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 6241361941) (lf 1134993976845107230) (lf 6241361941) (lf 6241361941)) (node (lf 8523341855) (lf 9297969746852769595420) (lf 8523341855) (lf 8523341855)) (node (lf 15772442787) (lf 130851816718356) (lf 15772442787) (lf 15772442787)) (lf 140204578824383)) (node (node (lf 10920940896786848227366) (lf 1026943873429831776) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1035945575395639430) (lf 7084387492795500675124) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835915977) (lf 127557308317776) (lf 136904835915977) (lf 136904835915977)) (lf 3244303)))) (node (node (node (node (lf 548899) (lf 3375401) (lf 548899) (lf 548899)) (node (lf 1342104577880981538) (lf 94568200896536) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 128106595131529) (lf 9371981942711529554020) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846266603) (lf 140753461313646) (lf 16846266603) (lf 16846266603))) (node (node (lf 7379454317793297612932) (lf 3342685) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1387141674337476628) (lf 102266258800686) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 134705007206549) (lf 8781713103371979554824) (lf 134705007206549) (lf 134705007206549)) (node (lf 1007733) (lf 8781695121958818873412) (lf 1007733) (lf 1007733))) (node (node (lf 10268893331) (lf 12886040640) (lf 10268893331) (lf 10268893331)) (node (lf 35738221977629) (lf 8412490000317058220056) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664186958) (lf 1163278) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 2072701)) (node (node (lf 6375596047) (lf 1144021519279570988) (lf 6375596047) (lf 6375596047)) (node (lf 106115691421873) (lf 9150611967044938924060) (lf 106115691421873) (lf 106115691421873)) (node (lf 1099005867797004484) (lf 114359142055956) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 70926889590849))) (node (node (node (lf 1597603) (lf 3506485) (lf 1597603) (lf 1597603)) (node (lf 130304812916909) (lf 109961632350236) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925339) (lf 96766150443016) (lf 1925339) (lf 1925339)) (node (lf 139104127639725) (lf 127555160834096) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1215997190170861574) (lf 3457383) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1515687) (lf 136351925076026) (lf 1515687) (lf 1515687)) (node (lf 122060220809366) (lf 103363488743436) (lf 122060220809366) (lf 122060220809366)) (node (lf 8121131093) (lf 8781650087062056714310) (lf 8121131093) (lf 8121131093))) (node (node (lf 84122774184073) (lf 17047249022) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916399599773) (lf 6862900449926877265948) (lf 103916399599773) (lf 103916399599773)) (node (lf 1144036915530088606) (lf 8191237152325639897102) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 141304224719085)) (node (node (lf 6509797401) (lf 1144021519816441908) (lf 6509797401) (lf 6509797401)) (node (lf 1614019) (lf 7084387486198430908456) (lf 1614019) (lf 1614019)) (node (lf 131407143297191) (lf 114361021104176) (lf 131407143297191) (lf 131407143297191)) (lf 141304224555201))) (node (node (node (lf 1105927) (lf 3195205) (lf 1105927) (lf 1105927)) (node (lf 97318524477583) (lf 123155906297886) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513262256791076936) (lf 8117414143935113560072) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 131407411994799) (lf 8560181066288524214332) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (node (lf 8120639513) (lf 139651399532616) (lf 8120639513) (lf 8120639513)) (node (lf 1126021967399051474) (lf 7674728317161321299980) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 16443547829) (lf 129757136912476) (lf 16443547829) (lf 16443547829))) (node (node (lf 1286173) (lf 878307490923020316) (lf 1286173) (lf 1286173)) (node (lf 9298010295745849426076) (lf 7379472334386467536924) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 141302345474257) (lf 8781641049076476379150) (lf 141302345474257) (lf 141302345474257)) (lf 2089087)) (node (node (lf 11745435815) (lf 1116999922857476160) (lf 11745435815) (lf 11745435815)) (node (lf 1630279) (lf 9297969755648862617644) (lf 1630279) (lf 1630279)) (node (lf 7047258185) (lf 122058944790596) (lf 7047258185) (lf 7047258185)) (lf 3211529))) (node (node (node (lf 1122313) (lf 3244369) (lf 1122313) (lf 1122313)) (node (lf 3288719401) (lf 136350717116456) (lf 3288719401) (lf 3288719401)) (node (lf 1744981) (lf 120955406614536) (lf 1744981) (lf 1744981)) (node (lf 8657952817) (lf 8560226106682844512324) (lf 8657952817) (lf 8657952817))) (node (node (lf 86321931657349) (lf 3473791) (lf 86321931657349) (lf 86321931657349)) (node (lf 137451705696443) (lf 138553901154406) (lf 137451705696443) (lf 137451705696443)) (node (lf 121510733455517) (lf 8781650055176219508748) (lf 121510733455517) (lf 121510733455517)) (node (lf 8523849851) (lf 9445777921807710224476) (lf 8523849851) (lf 8523849851))) (node (node (lf 33537050976269) (lf 878304193193394216) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114341567) (lf 8486340029205837201436) (lf 17114341567) (lf 17114341567)) (node (lf 59930430971973) (lf 8117360107336654782484) (lf 59930430971973) (lf 59930430971973)) (lf 1153061709118423230)) (node (node (lf 97318121824393) (lf 1144037459983581280) (lf 97318121824393) (lf 97318121824393)) (node (lf 40136939708425) (lf 9298023806540972556346) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899561) (lf 1802332) (lf 136904835899561) (lf 136904835899561)) (lf 3195157)))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 109961363914776) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 8707493781512778776584) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 107763951239216) (lf 1941613) (lf 1941613))) (node (node (lf 1171595) (lf 3318163) (lf 1171595) (lf 1171595)) (node (lf 103916265447573) (lf 105565196386356) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269653364884) (lf 8559928838321111941132) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 811091) (lf 114362497499206) (lf 811091) (lf 811091))) (node (node (lf 10671546515) (lf 14228676692) (lf 10671546515) (lf 10671546515)) (node (lf 68723839311901) (lf 8412526029114077249560) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202833862875) (lf 129751902421006) (lf 140202833862875) (lf 140202833862875)) (lf 68726792364093)) (node (node (lf 122608365592719) (lf 1035935128356700206) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197728441) (lf 9298194926834138529820) (lf 141300197728441) (lf 141300197728441)) (node (lf 61029942616135) (lf 127553281785876) (lf 61029942616135) (lf 61029942616135)) (lf 8658034785))) (node (node (node (lf 1409359877) (lf 3506487) (lf 1409359877) (lf 1409359877)) (node (lf 129754989985965) (lf 126454307012636) (lf 129754989985965) (lf 129754989985965)) (node (lf 5436465223) (lf 114358336749576) (lf 5436465223) (lf 5436465223)) (node (lf 138554371817644) (lf 8560280138883256778800) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 9961593105864873598982) (lf 3375473) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1368215) (lf 116561118134336) (lf 1368215) (lf 1368215)) (node (lf 1794139) (lf 1146892) (lf 1794139) (lf 1794139)) (node (lf 8389566517) (lf 8781713137456840015942) (lf 8389566517) (lf 8389566517))) (node (node (lf 101165338640532) (lf 878297595049787416) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115557138589) (lf 6346436651858344083484) (lf 106115557138589) (lf 106115557138589)) (node (lf 6510338141) (lf 9445615749340171108366) (lf 6510338141) (lf 6510338141)) (lf 141304224653501)) (node (node (lf 1297089471254331416) (lf 1008913531397734458) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1613893) (lf 8412580081105698816040) (lf 1613893) (lf 1613893)) (node (lf 1071984270166769830) (lf 129754184122416) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 9482770506747171569856))) (node (node (node (lf 4764803079) (lf 3162439) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221903) (lf 139648580960286) (lf 131403519221903) (lf 131403519221903)) (node (lf 1835217) (lf 7305793433487435923464) (lf 1835217) (lf 1835217)) (node (lf 131407344877742) (lf 127555966140476) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622837) (lf 138552693194836) (lf 16711622837) (lf 16711622837)) (node (lf 53332555767837) (lf 8707745985290935238668) (lf 53332555767837) (lf 53332555767837)) (node (lf 1693423836756607080) (lf 129757271130206) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 761885) (lf 1116999920441557020) (lf 761885) (lf 761885)) (node (lf 4362592303) (lf 8486276978811053899804) (lf 4362592303) (lf 4362592303)) (node (lf 140752589652176) (lf 107762072190996) (lf 140752589652176) (lf 140752589652176)) (lf 14093889002892771967038)) (node (node (lf 15503515811) (lf 1135017070347386952) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821732469624815622) (lf 8412616112101741101100) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731139051561) (lf 1622086) (lf 57731139051561) (lf 57731139051561)) (lf 3178765))) (node (node (node (lf 9740205152082650513412) (lf 3391829) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4362477613) (lf 98967589650476) (lf 4362477613) (lf 4362477613)) (node (lf 51132995510293) (lf 130851011411976) (lf 51132995510293) (lf 51132995510293)) (node (lf 7315726385) (lf 122058944790596) (lf 7315726385) (lf 7315726385))) (node (node (lf 117110136316053) (lf 13087506460) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548349) (lf 6198808653873847435288) (lf 1548349) (lf 1548349)) (node (lf 139103322218653) (lf 9445777877827245113356) (lf 139103322218653) (lf 139103322218653)) (node (lf 8523833403) (lf 8781713150650979549278) (lf 8523833403) (lf 8523833403))) (node (node (lf 121506572181645) (lf 1035935127954047016) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819226783) (lf 7822284264148849655836) (lf 12819226783) (lf 12819226783)) (node (lf 13134568226422340206660) (lf 8117414150532183326740) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 70927023841401)) (node (node (lf 128105521225897) (lf 1135032463510175844) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729796874309) (lf 9371846814931498893376) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117020816129425576) (lf 1949806) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3408153))))) (node (node (node (node (node (lf 286725) (lf 3277083) (lf 286725) (lf 286725)) (node (lf 1044931881915957384) (lf 1135043458626453624) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128106595147973) (lf 9372062987713613070400) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 130856648556636) (lf 7449976939) (lf 7449976939))) (node (node (lf 92919001325701) (lf 3408215) (lf 92919001325701) (lf 92919001325701)) (node (lf 106114751783081) (lf 123156845821996) (lf 106114751783081) (lf 106114751783081)) (node (lf 12544308434414017740820) (lf 9445723832432693313544) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8657903665) (lf 8560280149878373056580) (lf 8657903665) (lf 8657903665))) (node (node (lf 7822230218758660702340) (lf 13087637548) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33539064504365) (lf 6346436649659320827928) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135028616763703452) (lf 8191020979543525720078) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 16980598971)) (node (node (lf 120958896808084) (lf 878297596391964716) (lf 120958896808084) (lf 120958896808084)) (node (lf 4362592305) (lf 9150539909450900865052) (lf 4362592305) (lf 4362592305)) (node (lf 134706081112293) (lf 8781532965983954173972) (lf 134706081112293) (lf 134706081112293)) (lf 70927023808609))) (node (node (node (lf 1335431) (lf 3440943) (lf 1335431) (lf 1335431)) (node (lf 7315365933) (lf 86871887822876) (lf 7315365933) (lf 7315365933)) (node (lf 876623) (lf 8190993954647226564616) (lf 876623) (lf 876623)) (node (lf 8389501029) (lf 8781532981377116962864) (lf 8389501029) (lf 8389501029))) (node (node (lf 1206988891270258692) (lf 3391845) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 134152768102548) (lf 136351522422836) (lf 134152768102548) (lf 134152768102548)) (node (lf 52232641470535) (lf 7231790286609372577804) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056419) (lf 120959567364166) (lf 2056419) (lf 2056419))) (node (node (lf 7895918115861830975622) (lf 15436177510) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 95507501207548606221221916) (lf 8486529178191163850776) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 140202699612375) (lf 96766553096206) (lf 140202699612375) (lf 140202699612375)) (lf 114852675792886373586534460)) (node (node (lf 2080612377) (lf 878307492533633076) (lf 2080612377) (lf 2080612377)) (node (lf 1153027620231151800) (lf 7379535385880762466334) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407277777123) (lf 8707863083279293595668) (lf 131407277777123) (lf 131407277777123)) (lf 141304359002337))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9463472261) (lf 9463472261)) (node (lf 3288719375) (lf 94568603549726) (lf 3288719375) (lf 3288719375)) (node (lf 7449731143) (lf 129751499767816) (lf 7449731143) (lf 7449731143)) (node (lf 8523735147) (lf 8707908134668730171440) (lf 8523735147) (lf 8523735147))) (node (node (lf 783713206178758790) (lf 3391859) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3825639449) (lf 136352327729216) (lf 3825639449) (lf 3825639449)) (node (lf 8255168603) (lf 96766418878476) (lf 8255168603) (lf 8255168603)) (node (lf 16712114405) (lf 130855843250256) (lf 16712114405) (lf 16712114405))) (node (node (lf 6107389981) (lf 878294296783290396) (lf 6107389981) (lf 6107389981)) (node (lf 103915996946589) (lf 9150341751067296202780) (lf 103915996946589) (lf 103915996946589)) (node (lf 6510321745) (lf 8117504219226196017166) (lf 6510321745) (lf 6510321745)) (lf 139104127525053)) (node (node (lf 15235080355) (lf 954870336271843392) (lf 15235080355) (lf 15235080355)) (node (lf 11953940565910645915652) (lf 8486529186987256873000) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 57731273498665) (lf 120958896275516) (lf 57731273498665) (lf 57731273498665)) (lf 3252619))) (node (node (node (lf 11208302727) (lf 3195211) (lf 11208302727) (lf 11208302727)) (node (lf 1071953480082833550) (lf 105564391079976) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430150867) (lf 8781532959386884407304) (lf 14430150867) (lf 14430150867)) (node (lf 8657952877) (lf 7674737355146901635140) (lf 8657952877) (lf 8657952877))) (node (node (lf 83418980732527781374738436) (lf 3441021) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711622825) (lf 136354475212896) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441861148) (lf 122055186694156) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141303956185273) (lf 140753058660456) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6241624093) (lf 954870333990141982) (lf 6241624093) (lf 6241624093)) (node (lf 8523341883) (lf 9297942725255005323292) (lf 8523341883) (lf 8523341883)) (node (lf 15369789603) (lf 122055723565076) (lf 15369789603) (lf 15369789603)) (lf 141304358887615)) (node (node (lf 26940786663433) (lf 1144030866671910996) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035945575462789314) (lf 8486529189186280128556) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 136904835916005) (lf 1704016) (lf 136904835916005) (lf 136904835916005)) (lf 3326221)))) (node (node (node (node (lf 548871) (lf 3211553) (lf 548871) (lf 548871)) (node (lf 3959808045) (lf 85772107743256) (lf 3959808045) (lf 3959808045)) (node (lf 128106595147913) (lf 9372063005305799114848) (lf 128106595147913) (lf 128106595147913)) (node (lf 909419) (lf 130857453863016) (lf 909419) (lf 909419))) (node (node (lf 756688309476966532) (lf 3178845) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 105564995961004) (lf 138550008840236) (lf 105564995961004) (lf 105564995961004)) (node (lf 117112149942421) (lf 8707908112678497615880) (lf 117112149942421) (lf 117112149942421)) (node (lf 13577380159482921549872) (lf 8707863109667572662340) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 2080579607) (lf 13087703092) (lf 2080579607) (lf 2080579607)) (node (lf 68723570860077) (lf 9150341748868272947224) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690001951) (lf 107761669537806) (lf 53332690001951) (lf 53332690001951)) (lf 16846250171)) (node (node (lf 253967) (lf 1035935128222482476) (lf 253967) (lf 253967)) (node (lf 4362543153) (lf 9298167905236374257692) (lf 4362543153) (lf 4362543153)) (node (lf 9003074085041039229124) (lf 8191246162823429537812) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 70927023611969))) (node (node (node (lf 1597579) (lf 3391797) (lf 1597579) (lf 1597579)) (node (lf 59926672416781) (lf 98966515908636) (lf 59926672416781) (lf 59926672416781)) (node (lf 1486246157188972610) (lf 81372987424776) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 13429788191944845590572) (lf 8781587024572645507120) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 94567463469188) (lf 3359079) (lf 94567463469188) (lf 94567463469188)) (node (lf 319511) (lf 109963645616186) (lf 319511) (lf 319511)) (node (lf 122609976631447) (lf 8559955859918876213260) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 130855172161606) (lf 2007157) (lf 2007157))) (node (node (lf 31337759285257) (lf 16912572540) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115557187741) (lf 9372062965723380514840) (lf 106115557187741) (lf 106115557187741)) (node (lf 1008928926708973726) (lf 8560136005003482988558) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 139105067180253)) (node (node (lf 6509813785) (lf 1035935128759353396) (lf 6509813785) (lf 6509813785)) (node (lf 1597507) (lf 6862963506918730334248) (lf 1597507) (lf 1597507)) (node (lf 131407277777063) (lf 103365904662576) (lf 131407277777063) (lf 131407277777063)) (lf 141304358772929))) (node (node (node (lf 13221601413) (lf 3522881) (lf 13221601413) (lf 13221601413)) (node (lf 7449468943) (lf 105563719991326) (lf 7449468943) (lf 7449468943)) (node (lf 7449731087) (lf 8707655911099364409352) (lf 7449731087) (lf 7449731087)) (node (lf 8523735119) (lf 8560172059089269456956) (lf 8523735119) (lf 8523735119))) (node (node (lf 679955) (lf 3375481) (lf 679955) (lf 679955)) (node (lf 8120705081) (lf 126457259802696) (lf 8120705081) (lf 8120705081)) (node (lf 16846135515) (lf 8117414146134136815628) (lf 16846135515) (lf 16846135515)) (node (lf 16980549845) (lf 8781695128555888640080) (lf 16980549845) (lf 16980549845))) (node (node (lf 1270064576834289692) (lf 878300893853155356) (lf 1270064576834289692) (lf 1270064576834289692)) (node (lf 9298023808194401697964) (lf 6641602571436743295004) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 123710025212113) (lf 130851414065166) (lf 123710025212113) (lf 123710025212113)) (lf 9445872513899808129212)) (node (node (lf 6912548903) (lf 1026927930309902400) (lf 6912548903) (lf 6912548903)) (node (lf 1026930679425286276) (lf 9371981909726180720680) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500755017) (lf 114362363281476) (lf 66527500755017) (lf 66527500755017)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3342667) (lf 13355835527) (lf 13355835527)) (node (lf 1450033) (lf 123156577386536) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 8781541966586139164680) (lf 14430134419) (lf 14430134419)) (node (lf 7449944145) (lf 8707755023276515573828) (lf 7449944145) (lf 7449944145))) (node (node (lf 99516339626131) (lf 3383707) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228358203) (lf 138553766936676) (lf 4228358203) (lf 4228358203)) (node (lf 139103322218715) (lf 140746884644876) (lf 139103322218715) (lf 139103322218715)) (node (lf 136905574121656) (lf 8560289170271767347292) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 4093878285) (lf 774711504212951080) (lf 4093878285) (lf 4093878285)) (node (lf 12953575611) (lf 7084387479601361141788) (lf 12953575611) (lf 12953575611)) (node (lf 8634112179769926238370) (lf 140747421515796) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 140203773386943)) (node (node (lf 10920940892388331929608) (lf 1117015862219309152) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1646665) (lf 9297996781644673400884) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 129756331606096) (lf 136904835915945) (lf 136904835915945)) (lf 3260687)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408169) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1342130966160048162) (lf 98966247473176) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 128107132035209) (lf 76974940848136) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943843) (lf 7231970450385677025328) (lf 16040943843) (lf 16040943843))) (node (node (lf 900812294652502150) (lf 3162463) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1387172460931514421) (lf 105564793733166) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 134704470204565) (lf 9445795890026731372552) (lf 134704470204565) (lf 134704470204565)) (node (lf 958563) (lf 9445777908613570691140) (lf 958563) (lf 958563))) (node (node (lf 10671562903) (lf 13087801408) (lf 10671562903) (lf 10671562903)) (node (lf 68723839311925) (lf 9150359763266782461976) (lf 68723839311925) (lf 68723839311925)) (node (lf 105784551419033653416149022) (lf 120955809267726) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926889492573)) (node (node (lf 6375596055) (lf 878300895061114926) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744829) (lf 9298185919634883772444) (lf 141300197744829) (lf 141300197744829)) (node (lf 1099008066820260036) (lf 8781587009179482718228) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 8658067553))) (node (node (node (lf 7158066364012550996100) (lf 3522869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 116558702215196) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794187) (lf 103363220307976) (lf 1794187) (lf 1794187)) (node (lf 139104127590573) (lf 129754184122416) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1216014782356905990) (lf 3195245) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1515671) (lf 138550948364346) (lf 1515671) (lf 1515671)) (node (lf 118211594469526) (lf 107761535320076) (lf 118211594469526) (lf 118211594469526)) (node (lf 8121131061) (lf 9445732873716808532038) (lf 8121131061) (lf 8121131061))) (node (node (lf 101715094446217) (lf 702645114081869848) (lf 101715094446217) (lf 101715094446217)) (node (lf 139100906021037) (lf 7895918118056491204636) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843297) (lf 8560172033800502018062) (lf 1843297) (lf 1843297)) (lf 141304224719069)) (node (node (lf 6510092317) (lf 864793392365174842) (lf 6510092317) (lf 6510092317)) (node (lf 1630403) (lf 7379535391378320605224) (lf 1630403) (lf 1630403)) (node (lf 1071984270166999238) (lf 1441840) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 141303956119745))) (node (node (node (lf 1006706695) (lf 3227973) (lf 1006706695) (lf 1006706695)) (node (lf 131403519221927) (lf 126454441230366) (lf 131403519221927) (lf 131403519221927)) (node (lf 15034097864) (lf 8191201120230085984264) (lf 15034097864) (lf 15034097864)) (node (lf 140203773485231) (lf 114361826410556) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 115458788458643) (lf 3473785) (lf 115458788458643) (lf 115458788458643)) (node (lf 12953526453) (lf 123159530176596) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 107761535320076) (lf 1810525) (lf 1810525)) (node (lf 16443416757) (lf 130856648556636) (lf 16443416757) (lf 16443416757))) (node (node (lf 237589) (lf 954848892238331932) (lf 237589) (lf 237589)) (node (lf 9298023808193998979228) (lf 7822194192156302082076) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123709958095056) (lf 8781650056275731136526) (lf 123709958095056) (lf 123709958095056)) (lf 70927023726687)) (node (node (lf 11342766215) (lf 1135014321366990912) (lf 11342766215) (lf 11342766215)) (node (lf 56630687899719) (lf 7084387488397454164012) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047258153) (lf 129755526299716) (lf 7047258153) (lf 7047258153)) (lf 3227913))) (node (node (node (lf 40134926082057) (lf 3260753) (lf 40134926082057) (lf 40134926082057)) (node (lf 4362477615) (lf 138549740404776) (lf 4362477615) (lf 4362477615)) (node (lf 51132995625029) (lf 122054918258696) (lf 51132995625029) (lf 51132995625029)) (node (lf 7449747505) (lf 8707800059272789360708) (lf 7449747505) (lf 7449747505))) (node (node (lf 99516339658901) (lf 10201686040) (lf 99516339658901) (lf 99516339658901)) (node (lf 137451705696443) (lf 138555109113976) (lf 137451705696443) (lf 137451705696443)) (node (lf 139103053766813) (lf 9445732841830971326476) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615723) (lf 8781713149551467921500) (lf 8389615723) (lf 8389615723))) (node (node (lf 51129237020685) (lf 878307491728326696) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819325103) (lf 9150422815860589019164) (lf 12819325103) (lf 12819325103)) (node (lf 64328745918533) (lf 7231970434992514236436) (lf 64328745918533) (lf 64328745918533)) (lf 1153061708313116862)) (node (node (lf 128104984289447) (lf 1144037463741677664) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729796874311) (lf 8486529196882861523002) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108474212521) (lf 1818718) (lf 128108474212521) (lf 128108474212521)) (lf 3227925)))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 1335429) (lf 1335429)) (node (lf 4094042157) (lf 123155503644696) (lf 4094042157) (lf 4094042157)) (node (lf 1044945627757707400) (lf 5460875831733246869512) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742821) (lf 8117450194722365145136) (lf 7315742821) (lf 7315742821))) (node (node (lf 1155085) (lf 3342687) (lf 1155085) (lf 1155085)) (node (lf 134702859460757) (lf 109963242962996) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098995421161226388) (lf 9445372553860781031436) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1666398940121808978) (lf 8191291226307494019142) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 14429642899) (lf 14362894422) (lf 14429642899) (lf 14429642899)) (node (lf 33538661785629) (lf 9297969744653746339864) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025195679) (lf 130851414065166) (lf 123710025195679) (lf 123710025195679)) (lf 114852675792889672658419804)) (node (node (lf 104464276177038) (lf 1116999921649516590) (lf 104464276177038) (lf 104464276177038)) (node (lf 141300197728433) (lf 9298275991627431346204) (lf 141300197728433) (lf 141300197728433)) (node (lf 61029808365639) (lf 129752305074196) (lf 61029808365639) (lf 61029808365639)) (lf 8658034753))) (node (node (node (lf 4630585349) (lf 3522871) (lf 4630585349) (lf 4630585349)) (node (lf 129754184654988) (lf 136349911810076) (lf 129754184654988) (lf 129754184654988)) (node (lf 6376005711) (lf 1114120) (lf 6376005711) (lf 6376005711)) (node (lf 1135037413930598572) (lf 8707854091473201627184) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 96217938911367) (lf 3441009) (lf 96217938911367) (lf 96217938911367)) (node (lf 104465954029718) (lf 117660629778496) (lf 104465954029718) (lf 104465954029718)) (node (lf 6376104027) (lf 120955675049996) (lf 6376104027) (lf 6376104027)) (node (lf 7852564565) (lf 120960238452816) (lf 7852564565) (lf 7852564565))) (node (node (lf 828746454143238280) (lf 1035935126880305176) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 139101174472885) (lf 6420223628153316507676) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010329681) (lf 7674737325460087685134) (lf 70925010329681) (lf 70925010329681)) (lf 141304224522429)) (node (node (lf 1297089473536049180) (lf 1116999922454822970) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 55531042054213) (lf 9298023796645367906344) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071983720075411622) (lf 130853695766576) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1157564759124213952))) (node (node (node (lf 1543626759) (lf 3211591) (lf 1543626759) (lf 1543626759)) (node (lf 131403384938639) (lf 94569274638376) (lf 131403384938639) (lf 131403384938639)) (node (lf 15034097864) (lf 7674728314962298044424) (lf 15034097864) (lf 15034097864)) (node (lf 139654017663150) (lf 129754989428796) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526441) (lf 139652204838996) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057693) (lf 9445615748240659480588) (lf 68725987057693) (lf 68725987057693)) (node (lf 13872528070710125199416) (lf 130856782774366) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1946329101) (lf 1135014318951071772) (lf 1946329101) (lf 1946329101)) (node (lf 4362592287) (lf 9150359765465805717532) (lf 4362592287) (lf 4362592287)) (node (lf 6913040483) (lf 108861583835156) (lf 6913040483) (lf 6913040483)) (lf 141304358985967)) (node (node (lf 11745419399) (lf 1144024269602144328) (lf 11745419399) (lf 11745419399)) (node (lf 98531217821735768159698950) (lf 9150485875051465343020) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032777) (lf 120959567364166) (lf 8121032777) (lf 8121032777)) (lf 3195149))) (node (node (node (lf 9740205152083657170950) (lf 3473749) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 4362477609) (lf 102266124582956) (lf 4362477609) (lf 4362477609)) (node (lf 64327672045589) (lf 140746616209416) (lf 64327672045589) (lf 64327672045589)) (node (lf 8657936465) (lf 127556503011396) (lf 8657936465) (lf 8657936465))) (node (node (lf 117110136348821) (lf 10604339230) (lf 117110136348821) (lf 117110136348821)) (node (lf 35738222026805) (lf 6346382606463792283672) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053717661) (lf 81373390077966) (lf 139103053717661) (lf 139103053717661)) (node (lf 8255266875) (lf 9445804944504986124382) (lf 8255266875) (lf 8255266875))) (node (node (lf 121508719730837) (lf 1116999921246863400) (lf 121508719730837) (lf 121508719730837)) (node (lf 17114325167) (lf 9298023790048298139676) (lf 17114325167) (lf 17114325167)) (node (lf 13134604257418583777348) (lf 7305793440084505690132) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 8658083965)) (node (node (lf 128104984289417) (lf 1144039662764933220) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535120437257) (lf 9150593972437638709312) (lf 44535120437257) (lf 44535120437257)) (node (lf 1049465172316979368) (lf 2097280) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490073))))) (node (node (node (node (node (lf 548869) (lf 3293467) (lf 548869) (lf 548869)) (node (lf 1044936279962468488) (lf 1144050654123114616) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 110514274869385) (lf 8486529204579442917448) (lf 110514274869385) (lf 110514274869385)) (node (lf 893035) (lf 140752253354076) (lf 893035) (lf 893035))) (node (node (lf 110511187370117) (lf 3424599) (lf 110511187370117) (lf 110511187370117)) (node (lf 106114751766697) (lf 125355869110316) (lf 106114751766697) (lf 106114751766697)) (node (lf 12544308438262509764628) (lf 8560289124092278980616) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7047094321) (lf 8707854102468317904964) (lf 7047094321) (lf 7047094321))) (node (node (lf 7822230220957683957892) (lf 11678081070) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33539064504349) (lf 7084306412609045069848) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135030266232471708) (lf 8781316789903305113614) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 17114816747)) (node (node (lf 120958896808076) (lf 878307491996762156) (lf 120958896808076) (lf 120958896808076)) (node (lf 4362575921) (lf 9298113862040845713436) (lf 4362575921) (lf 4362575921)) (node (lf 130307766132933) (lf 9445615752638705991700) (lf 130307766132933) (lf 130307766132933)) (lf 70927023808577))) (node (node (node (lf 1597575) (lf 3178801) (lf 1597575) (lf 1597575)) (node (lf 7315234829) (lf 92369446043676) (lf 7315234829) (lf 7315234829)) (node (lf 745539) (lf 8707502788712033533960) (lf 745539) (lf 745539)) (node (lf 7315693613) (lf 9445615768031868780592) (lf 7315693613) (lf 7315693613))) (node (node (lf 95118293049477) (lf 3424613) (lf 95118293049477) (lf 95118293049477)) (node (lf 134153036538004) (lf 138550545711156) (lf 134153036538004) (lf 134153036538004)) (node (lf 1540282755446358038) (lf 81373255860236) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 2056403) (lf 122059079008326) (lf 2056403) (lf 2056403))) (node (node (lf 1253401) (lf 15436636262) (lf 1253401) (lf 1253401)) (node (lf 95509714830349899919622172) (lf 9150611964845915668504) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 122610245099679) (lf 8191147080333092323342) (lf 122610245099679) (lf 122610245099679)) (lf 141304224768237)) (node (node (lf 4362330141) (lf 900827139937992756) (lf 4362330141) (lf 4362330141)) (node (lf 1153027620231151792) (lf 8412553054010376405022) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 128108608643271) (lf 8781650059574266019860) (lf 128108608643271) (lf 128108608643271)) (lf 141304359002305))) (node (node (node (lf 10000343173) (lf 3375425) (lf 10000343173) (lf 10000343173)) (node (lf 7449485359) (lf 95668115193886) (lf 7449485359) (lf 7449485359)) (node (lf 5302181903) (lf 130851011411976) (lf 5302181903) (lf 5302181903)) (node (lf 7449960495) (lf 8781695110963702595632) (lf 7449960495) (lf 7449960495))) (node (node (lf 1543675923) (lf 3473779) (lf 1543675923) (lf 1543675923)) (node (lf 8120639541) (lf 138551351017536) (lf 8120639541) (lf 8120639541)) (node (lf 778331) (lf 8117360102938608271372) (lf 778331) (lf 778331)) (node (lf 16712114389) (lf 140751448047696) (lf 16712114389) (lf 16712114389))) (node (node (lf 6107389983) (lf 774704907143184412) (lf 6107389983) (lf 6107389983)) (node (lf 139100905971885) (lf 9297915703657241051164) (lf 139100905971885) (lf 139100905971885)) (node (lf 8657838173) (lf 122055320911886) (lf 8657838173) (lf 8657838173)) (lf 9445872513900345131228)) (node (node (lf 15167963299) (lf 963877535526600768) (lf 15167963299) (lf 15167963299)) (node (lf 125908377215173) (lf 9150611973642008690728) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121032807) (lf 129754989428796) (lf 8121032807) (lf 8121032807)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 3244363) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176731410574) (lf 109962437656616) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14698586323) (lf 7674737322161552801800) (lf 14698586323) (lf 14698586323)) (node (lf 7449976913) (lf 108864805060676) (lf 7449976913) (lf 7449976913))) (node (node (lf 83418980840616371656237060) (lf 3473789) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16711622809) (lf 138553498501216) (lf 16711622809) (lf 16711622809)) (node (lf 12839492372788973043740) (lf 127552744914956) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 140754200461544) (lf 130857722298476) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1946329101) (lf 1008913529518686238) (lf 1946329101) (lf 1946329101)) (node (lf 4228243487) (lf 6862999529118679597084) (lf 4228243487) (lf 4228243487)) (node (lf 15772475619) (lf 127553281785876) (lf 15772475619) (lf 15772475619)) (lf 141304358756543)) (node (node (lf 31339370061833) (lf 1035945575126450262) (lf 31339370061833) (lf 31339370061833)) (node (lf 963880284776317062) (lf 9150611975841031946284) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108608659657) (lf 120960238452816) (lf 128108608659657) (lf 128108608659657)) (lf 3162383)))) (node (node (node (node (lf 286739) (lf 3277089) (lf 286739) (lf 286739)) (node (lf 3959791651) (lf 86871619387416) (lf 3959791651) (lf 3959791651)) (node (lf 128107132035269) (lf 9150621013826612281444) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 130857722298476) (lf 16040960235) (lf 16040960235))) (node (node (lf 900803497552822404) (lf 3195229) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105564995961000) (lf 139649520484396) (lf 105564995961000) (lf 105564995961000)) (node (lf 134705007206597) (lf 8781695088973470040072) (lf 134705007206597) (lf 134705007206597)) (node (lf 13577380159482652917808) (lf 9445732872617296904260) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 5838675991) (lf 12483387450) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860061) (lf 9371702677753190219800) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701855) (lf 108861181181966) (lf 69825498701855) (lf 69825498701855)) (lf 16846119099)) (node (node (lf 778271) (lf 1116999921515298860) (lf 778271) (lf 778271)) (node (lf 8657575985) (lf 9371954881531346681884) (lf 8657575985) (lf 8657575985)) (node (lf 1099008067021611234) (lf 8560181044298291658772) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 8658067577))) (node (node (node (lf 1335443) (lf 3424565) (lf 1335443) (lf 1335443)) (node (lf 59927477723149) (lf 102265050841116) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794243) (lf 8117233999950018412552) (lf 1794243) (lf 1794243)) (node (lf 139104127639781) (lf 120958090969136) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 94568470126730) (lf 3408231) (lf 94568470126730) (lf 94568470126730)) (node (lf 1396149973103722518) (lf 125356808634426) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 122609976533143) (lf 9445399575458545303564) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389599349) (lf 140750776959046) (lf 8389599349) (lf 8389599349))) (node (node (lf 3825410057) (lf 16913031292) (lf 3825410057) (lf 3825410057)) (node (lf 139101174472891) (lf 9372080980121890029592) (lf 139101174472891) (lf 139101174472891)) (node (lf 1144037465621479582) (lf 8781496933888400261134) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 139105067180221)) (node (node (lf 6510092319) (lf 1116999922052169780) (lf 6510092319) (lf 6510092319)) (node (lf 565315) (lf 8412490009113151242280) (lf 565315) (lf 565315)) (node (lf 128108608413863) (lf 107763951239216) (lf 128108608413863) (lf 128108608413863)) (lf 141304224751841))) (node (node (node (lf 13221666949) (lf 3547567) (lf 13221666949) (lf 13221666949)) (node (lf 61026049777679) (lf 109961766567966) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 7231970428395444469768) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 9445615774628938547260) (lf 8523735087) (lf 8523735087))) (node (node (lf 10134659219) (lf 3408249) (lf 10134659219) (lf 10134659219)) (node (lf 3825541145) (lf 136352864600136) (lf 3825541145) (lf 3825541145)) (node (lf 14967070931) (lf 8560136003903971360780) (lf 14967070931) (lf 14967070931)) (node (lf 16980549813) (lf 122060555403356) (lf 16980549813) (lf 16980549813))) (node (node (lf 1270064576834273298) (lf 878304192388087836) (lf 1270064576834273298) (lf 1270064576834273298)) (node (lf 9298023808194401697948) (lf 6862963500321660567580) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 141302345490653) (lf 8560280120191559106574) (lf 141302345490653) (lf 141302345490653)) (lf 9335178535360133824700)) (node (node (lf 6912598055) (lf 1035935129564659776) (lf 6912598055) (lf 6912598055)) (node (lf 8412670170696942895236) (lf 6862999537914772619308) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500754985) (lf 1605700) (lf 66527500754985) (lf 66527500754985)) (lf 3383707))) (node (node (node (lf 13355901063) (lf 3178833) (lf 13355901063) (lf 13355901063)) (node (lf 26941189365801) (lf 125355600674856) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569875) (lf 114358336749576) (lf 14698569875) (lf 14698569875)) (node (lf 7449944113) (lf 114362363281476) (lf 7449944113) (lf 7449944113))) (node (node (lf 117108525670547) (lf 3408255) (lf 117108525670547) (lf 117108525670547)) (node (lf 499771) (lf 139653278580836) (lf 499771) (lf 499771)) (node (lf 123709890977949) (lf 8560280119092047478796) (lf 123709890977949) (lf 123709890977949)) (node (lf 140754200363192) (lf 8707863122861712195676) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 6241361933) (lf 783718703467708456) (lf 6241361933) (lf 6241361933)) (node (lf 12953575599) (lf 7379535384781250838556) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 7231916391796985692180) (lf 1876069) (lf 1876069)) (lf 1153061709118554334)) (node (node (lf 89464347826477860678582280) (lf 1117015865977405536) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535120453701) (lf 7822284277342989189172) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608430249) (lf 130855843250256) (lf 128108608430249) (lf 128108608430249)) (lf 3326223)))) (node (node (node (node (lf 1106053) (lf 3424553) (lf 1106053) (lf 1106053)) (node (lf 1342130966965370924) (lf 102264782405656) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1044949476249747652) (lf 76974940848136) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16846282987) (lf 103365904662576) (lf 16846282987) (lf 16846282987))) (node (node (lf 900812294652502148) (lf 3211615) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11363716799950966136852) (lf 138550143057966) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1098999269653364932) (lf 78074720927756) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 958547) (lf 8781713136357328388164) (lf 958547) (lf 958547))) (node (node (lf 10268893319) (lf 13423370312) (lf 10268893319) (lf 10268893319)) (node (lf 35738221912093) (lf 9297933715856727310360) (lf 35738221912093) (lf 35738221912093)) (node (lf 105785658228184424664121374) (lf 122055320911886) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926889492541)) (node (node (lf 6375596047) (lf 878307492130979886) (lf 6375596047) (lf 6375596047)) (node (lf 141300197744817) (lf 9371972895929856196636) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099008067021611204) (lf 120956211920916) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 8658067521))) (node (node (node (lf 1089541) (lf 3359031) (lf 1089541) (lf 1089541)) (node (lf 130304812884109) (lf 123155772080156) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925259) (lf 107761266884616) (lf 1925259) (lf 1925259)) (node (lf 138554371817700) (lf 130853695766576) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1216014783430647814) (lf 3309933) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1564839) (lf 139650460008506) (lf 1564839) (lf 1564839)) (node (lf 122060220711062) (lf 108861046964236) (lf 122060220711062) (lf 122060220711062)) (node (lf 8389566565) (lf 8707908146763358076998) (lf 8389566565) (lf 8389566565))) (node (node (lf 828746454143238280) (lf 878287699444989976) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 139100906021021) (lf 8264852999531353325596) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332690051153) (lf 8707745986390446866446) (lf 53332690051153) (lf 53332690051153)) (lf 141304224719037)) (node (node (lf 6510092313) (lf 878307492936286266) (lf 6510092313) (lf 6510092313)) (node (lf 1728707) (lf 9297996775047603634216) (lf 1728707) (lf 1728707)) (node (lf 1071984270166999206) (lf 120958090969136) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 1157564759124410592))) (node (node (node (lf 1543577607) (lf 3260741) (lf 1543577607) (lf 1543577607)) (node (lf 105015240155279) (lf 136350046027806) (lf 105015240155279) (lf 105015240155279)) (node (lf 15034097864) (lf 8560136001704948105224) (lf 15034097864) (lf 15034097864)) (node (lf 140203773452463) (lf 120958896275516) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1220629) (lf 3506553) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 125358553464916) (lf 12416622761) (lf 12416622761)) (node (lf 68725718605909) (lf 8117450174931155845132) (lf 68725718605909) (lf 68725718605909)) (node (lf 9298276040562678857908) (lf 140752253354076) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 237581) (lf 954870333855924252) (lf 237581) (lf 237581)) (node (lf 1564735) (lf 8264916049926136627228) (lf 1564735) (lf 1564735)) (node (lf 140752589668572) (lf 8781695092272004923406) (lf 140752589668572) (lf 140752589668572)) (lf 14093889002893577404478)) (node (node (lf 15503532199) (lf 1144019867797536832) (lf 15503532199) (lf 15503532199)) (node (lf 98530627489893313900199942) (lf 9297996777246626889772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 130855037943876) (lf 66527500738633) (lf 66527500738633)) (lf 3260681))) (node (node (node (lf 9740061028098481635332) (lf 3342673) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 35737416605737) (lf 139649252048936) (lf 35737416605737) (lf 35737416605737)) (node (lf 51132995624981) (lf 127552476479496) (lf 51132995624981) (lf 51132995624981)) (node (lf 8657936489) (lf 8781587035567761784900) (lf 8657936489) (lf 8657936489))) (node (node (lf 117108525703317) (lf 13087473688) (lf 117108525703317) (lf 117108525703317)) (node (lf 16778756283) (lf 139654620758136) (lf 16778756283) (lf 16778756283)) (node (lf 139103322218709) (lf 8707908114877520871436) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389615675) (lf 9445795936206219739228) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569869) (lf 954870334661230632) (lf 51131384569869) (lf 51131384569869)) (node (lf 12819325087) (lf 9297996768450533867548) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076773038304280644) (lf 7305757411287486660628) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 1148555359906676926)) (node (node (lf 128104447402121) (lf 1035953271707844708) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120453641) (lf 9298194943326812946490) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835670185) (lf 1900648) (lf 136904835670185) (lf 136904835670185)) (lf 3277077)))) (node (node (node (node (lf 1597573) (lf 3260715) (lf 1597573) (lf 1597573)) (node (lf 3288702989) (lf 136349643374616) (lf 3288702989) (lf 3288702989)) (node (lf 1044949476249747592) (lf 78074452492296) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8389501035) (lf 8191237171017337569328) (lf 8389501035) (lf 8389501035))) (node (node (lf 147336437276676) (lf 3490145) (lf 147336437276676) (lf 147336437276676)) (node (lf 103366442524820) (lf 123157382692916) (lf 103366442524820) (lf 103366442524820)) (node (lf 9003002017000365523092) (lf 81373255860236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056437) (lf 8560226107782356140102) (lf 2056437) (lf 2056437))) (node (node (lf 10671546503) (lf 15033524320) (lf 10671546503) (lf 10671546503)) (node (lf 68723570810925) (lf 9371756720948718764056) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862871) (lf 140747018862606) (lf 140202833862871) (lf 140202833862871)) (lf 114852675792889672658419772)) (node (node (lf 122056462221454) (lf 1135014320159031342) (lf 122056462221454) (lf 122056462221454)) (node (lf 141300197695665) (lf 9372062967922403770396) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808136231) (lf 130851816718356) (lf 61029808136231) (lf 61029808136231)) (lf 70926620958785))) (node (node (node (lf 1409392645) (lf 3178813) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877965025420) (lf 138548935098396) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7449747535) (lf 120955406614536) (lf 7449747535) (lf 7449747535)) (node (lf 138554371768492) (lf 8781641067768174051376) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 86871016292486) (lf 3457393) (lf 86871016292486) (lf 86871016292486)) (node (lf 1515577) (lf 123158187999296) (lf 1515577) (lf 1515577)) (node (lf 6241869907) (lf 129751768203276) (lf 6241869907) (lf 6241869907)) (node (lf 7852564533) (lf 122059750096976) (lf 7852564533) (lf 7852564533))) (node (node (lf 101165338640520) (lf 1116999920173121560) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115557073053) (lf 6862945485923151052828) (lf 106115557073053) (lf 106115557073053)) (node (lf 6510338129) (lf 108861181181966) (lf 6510338129) (lf 6510338129)) (lf 139104664527069)) (node (node (lf 1297089473536032792) (lf 1135014320964337722) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 11953940565910847266882) (lf 8412616109902717845544) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1908841) (lf 107764756545596) (lf 1908841) (lf 1908841)) (lf 1157564758855778496))) (node (node (node (lf 4764852231) (lf 3227975) (lf 4764852231) (lf 4764852231)) (node (lf 131404458745999) (lf 95668786282536) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167571) (lf 107761266884616) (lf 5839167571) (lf 5839167571)) (node (lf 139654017630382) (lf 130854501072956) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 46732801155093) (lf 3375485) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526425) (lf 123159664394326) (lf 12953526425) (lf 12953526425)) (node (lf 68725718556701) (lf 108861046964236) (lf 68725718556701) (lf 68725718556701)) (node (lf 1693423836756607032) (lf 140752387571806) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 6241361941) (lf 878300893987373086) (lf 6241361941) (lf 6241361941)) (node (lf 8523358271) (lf 9297933718055750565916) (lf 8523358271) (lf 8523358271)) (node (lf 7181475939) (lf 114359142055956) (lf 7181475939) (lf 7181475939)) (lf 141304358985951)) (node (node (lf 15503581351) (lf 1035944475614822484) (lf 15503581351) (lf 15503581351)) (node (lf 127008023060679) (lf 8265096202707324796972) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121032745) (lf 122059079008326) (lf 8121032745) (lf 8121032745)) (lf 3244301))) (node (node (node (lf 9740205152083657170948) (lf 3490133) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11215908654132681343016) (lf 105564659515436) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12544308438262509879364) (lf 8560280116893024223240) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8657936433) (lf 129755526299716) (lf 8657936433) (lf 8657936433))) (node (node (lf 6641530511650192507012) (lf 13087522846) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35738222026797) (lf 6862891440528599253016) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135030266232520916) (lf 7231790287708884205582) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17114833147) (lf 8781713156148537688168) (lf 17114833147) (lf 17114833147))) (node (node (lf 121508719730829) (lf 1135014319756378152) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325151) (lf 8486403079600620503068) (lf 17114325151) (lf 17114325151)) (node (lf 130307766132963) (lf 107762072190996) (lf 130307766132963) (lf 130307766132963)) (lf 70927023841377)) (node (node (lf 128105521160329) (lf 1117019164512288870) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259970569) (lf 9371954901322555981888) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129196200) (lf 122060555403356) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3162395))))))
set_option maxRecDepth 524288 in
private def p32457 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x243c494891912160b343598f0311eb3e7c14b41a393920b2c47a8fbb034624b43d28968834723d47dd82cb03461e942a88d2712d5272647a8fbb1f9e244a0d1c1a31f763fea4b4cfcb0ab5068e3a989c913ae38e42a38541013606bc0da838b0f3e38c47178e171ede25a409d817d0346250a4b4c2e71fde25a24e4cfd313913ffe1738f3c93af275c7fb896293af026c08a88ed033a0dfc4eb4ffd8306250a7fdcff711f93f9e04d8fe69ff314bc7f84fe79a4a093471b4fd181360dc4090819c91eb3f4c48942cb8596247c7e88ff91fce3ff447a4fe79fe23fe47e882cb1ff63f9a7f8c09b033e3fc27fec09b035a23f47f783710742067419f832d0576240c4878261041a241a7fdc2df1ede03dc09d4ff985961c4c7f9c43511f2140c7f94f6f805a00ac00c802102323dba7f3c2cb123e1c4c21a84ff123213647174fd18596247c48987991fa63f440db81b51fde23d447c81151fce04ea165c2cb1fef026c0c68d2485970b2c47e4ff381323fda165c2cb086e026c7dd893112260dc40ce82bb04c2241c32e864f1c6d3fbe04d8fe3856a0ac40ce48ed81363f8a165c2cb1c721e044768fbb126123b67f988fc85971de47f98fef0132026c47e8fbb033e142449886f31ff20d7c3ac88f511d606c416588ed11f2211c0c382fb07213fe604d8099022a0674158813b1fce23e47fbc15702b6331a7f3c09b022a06741ab819f0a1224c47f386f30eb2211c7fac8ed11d53fce7f783830132062c1ae8ff30ef23f3c655818703060bec06b80f501ee242c48c82c10d820a5c7cf83909fdf3fbc2a78ff38f2e38e27f7cfef1fe323f4693c09b031e06346934fef81363eec0cf854f1c721e044984fed898e065c0a54feb85720ea27f4c0c902953f9e04d811501ea0674485837706e2243c78189129fcb1fa4429c8dd10a53f8e1b883a9056a06727f0c14b1fbf3c8c3ed4fdb9fb6027a7bbc5f71eed3f7623284b49fb70f047ecc7e5108a21627ebc37b04c20aec0ce4fd590be232c3f5484d909a213c4744fd3805a00ac00c802101363f440cf852906fe06747b7891f036e23d27e8c8fd035e247a7e7c8fd035623d2417c8d3105d3f3606f82969f9713ec655c8f9195623f27e4c1d70b713f1e2bf86aa9f8b3eac14b4fc385ca3e727dac3710751281e1be865a93a327443ce879b139120d641a8a0691071acc78e86e11f7e220a798c1eb055e3cc440949f38d9e0a9241acfb513e51f363e688349f831bfc3b74cab834e244a4d4c099031e055c655494b919e21ee471887a8f971f2c09847fd93521ff44a54fbf91da23327d8c2d11f613ef649687931225206646088188ffb03743fe4fbb8136148c0cf49f393ae1e7c4f94fb99096234646988d09f6f1b2c3a547cb8f96235a7dac7850f0e27227d9c6ff0e913ec60f786e11f5f206446088d49f5b0b4435a86e1052a3eae41688ce83470dfc0ce419f833e0ae40d14fa983763e9e3ee88dd10193e96367874a9f471f3442647fd81321ff2461c15719dd22ce44488c111651f3e3e788c30d391fee41687fa9f4315842dc4f9f909220b6471882c906f1f3c41b82ae902f234c40b48ad91da22b27cec6c30dd122fe46088be93db1b4c15249d193a21e844f647fd82ae056c65447cb8f961ff27cdc3ef186d3e6638586aa9f2f36ec1138cb09f2b22b44768812976323b444142678dfe1dc2132c265056e099a3fbc8570ea322e43fb474d8ea21a7c3a64b4196822ec41838bb29f271c1417b4f9182323e3e23284b29f1b1b147b845978d961d3c352858e8b231b343a743ab83b615a42db41418b221a842cb413982820ad409c43a787560ac41d34f8b85ca3e2636386ec9f0f0ac415b82069f0b1eb47c1c3730ee53e0617182089eff026402580aa9efb0e7c1cb82bc90ab232c42a4f7b856e0e8a7bcc04b02f602aa41cc2e10ddd209602683cc84a30944157882511a620e21f4c3b507d102b604c804d01593dde17286ee940f281c4f6878d13a1128625982b90ee5126624c86a309413dd634f86a7092d3dce08c813e8417075c2dd4205840a0acc1054f7185ca1bb27b7c115022614b421a80349edb0b9c3774f6b85ce1bb27b4c09b01813d9e0ef8f658ac216da7b1c6c50dcd3d8625986a70ee53d7e04d80bf01820244047812106f60b8c78d4f4187f23d027aec0990159206e46d881a9eb7054c2824f59875e15cc01e83c29eaf04ac6d04f558fc23d4e45c88909ea30634410c05f088e02d23e3c7c710413d3e30784389e9b0f0c3e2c7c510a93d2e26786aa9e931cfc3554f478c1e18e240ec8dd10393d1602f8f43849202da78fcf1f10393d0602d807a9e7f183412382149e7b1b0c3754f3b804a007479cc1fd01213cde048808f1e6b0b8c10148c5894e1a7444288e311891f163e287df0141216e46d885a9e670abc4158f3191da20da797c81b11b61f6a796c05f016d3cae02080a081e70dfc37f80f29e53109410a4f278fb63c9646d87e69e47236c3ff4f2190023c7e46e87e8913f228444f4f1d88be129a079c5230f4a1dca074c0e901e600d278dc1d705790bd61bc870b05e93c6635e86271e193c5e16f813a9e2b195c789c1df0b793c462e085d517913c3e0eb85b69e1b17042ae85789e170b0418882949e1304642594f0783f607d415e4f0580de0faa781c2c105fa0e42780c55d0b41) (ReplayFast.packedGroup 6 0x47c01a50d99e4a02d286bc8050fda02d286ac5ab07c9434e1e590d18da2163a867c245219a1fa405b50cd903a181c12288630026085200ac01510d9425684a83c2a1971b4c864c2d90541431e1f983c0a183430410a50c5911a138a861cf9501194306411886ca17f013405550bd8866196285dc7770f7142e62e985d500f542de1f6809087bb128c1ee50b5897a21b2859c4c3029942c624686aaa15f05d401f80a4a15b013c1e850ab885613921e2c47b078942a62f285610b1d429e0248067080e0242850cf23098642840a550a5897a1f22851cf230986053c850c0110f9140e62619038a13f166c1ec509d8072027a84dc04f09220f4284cc25b1ed1425e2028fcea09316ac32d48c7898e231a814c0550169403e1168ffa9fc3096c0614fd180aa02da7afc06d01893d361248f2c9e63065c7f68f03801202d274ec5ab07d102ee00580ba91c707cc0fc82bc91c301b405f48dd80aa1f6c79280b691b702dc005821491a700e479848cb80c23d7a464c0411e99231e01f8fe091830ebc82448a98c2e403a453c0471fa10f061d783c0878b0ebc1e243bf875e0efa1e1c3af07850f761d883dc87b70ec41ed43d987620f621ebc3b107ad22961ac8f0291433a7421d9028908b234c4534015908a0052411c8451045202642288088ff321143fc47ef908a1fba431c8dd10c5222e450888a90ff228443f489b918222a244ac8e311c121ae47188a49087226c421485f9196217a3e4c8db0f911f0e46d87c290d3236c44a469d91921a72433c8c70d3910b6434842c90cb219c216486390ca10b241dc86b08591f26431842c855f20ec15740158f9200523e1c7c300293cb62238f2c9a4f01241e649d786d2275a236c46d1a4d3d661ff8f5887d70ed41f543e5876a0f92062c09b01893c161da8f0488e30edc23840af813202ba054c09901513c2e35f8f0a87cf0ed41f3456d877215b21e4c3b307910f461d983d0879f0ecc1e743cd87660f3205fc09b017d02ae04c80aa9f9f0ecc7e74f8d8be63e327bcc0991ef120961d98824917311cc2804899917222627f0c15d01923f84052509590a61f4a849c5a70d553b262668ec8a123094c15e508f8b021624355508d8766107c1e6508b84b6196a844c05f07621f4c3f4885d00f201ec05a80b707ae043c1b381cb1e613e560318f94a10f16642fe4f9580ca0af2798cff100f20b3c79847d99f2a07aa04bc8450fb1025604a8017012d42162a9845aa107016c7f8481f8846207a060c09b00d6097406050818d961d3a83fc46709a53b2626586aa9d3b3a7422184451d9141f632a8438a0f73c4c2fd507983fe0af283bc187145141d610b884f8f8e201a41ec2af109e20f2400c8dd100141ce30085ff0ac216f2838c6e30f8141be20c85fc87970ecc1e5506d82ae056c666407d83d201f2835c7d30fbb23743ee5069871e1c545635067876e10e2832c039209d418e1c78e609c9f392c38a8e4e9123224445c8856a0c31324280505f8e121dca7fbc0391fed417603080470119198635286170b72198282dc23b1eb941662a384e4a0af124c355902b077210e2458c8d3116141560a7800f0431414e3de874f0d861efa828c4650d55413e0f48f40a09b090c0c580c2a0970ecc2098fcea09301042b98f4ca08f04547df5045911e21c23f9c7d300ff23743f9407d80fe000403e5043881e1152820c2b9074140ee1d9903b09fd40fe2478489205540f63f0880f037d40ee247848920591fd646587f4a07303240a747ff8ffe236c428488791a6221a81bc1d304c540d62a6845aa06706e4818c7ff11b6202a817c061008a0242408c845102140b621c902b8c2e185435540c38136030a805c3870379207e80582ef103e20140a64e9da0523a8c2248e9ca05310fc21e8eb2a04f1db429750258ec61972811c70505e540861dc86aa90832374420501f85be0e82805c425201540762118fe8a03714d422d5019876610447e7501780c23da280ac14b001e3cfa809c3ed08ad40462a8845a8fcb21143f2500f8eba1972407c8b9101d223e46e888ea01b10fc756500b85de085a804c4c90ec6153c297500181324002803c17109c940160b080a2a007026c800c061017d3fee01c80a09ff314d42814ff7813e1f6c3ee88db11ba1ffc3e9814b001201ea7f9c5491dad3fc601c807a9fdf055c7e580c91fc1201645c88048e571cac39b86aa9fcf15147674fdb8b5610141f44829913620a27ebc8771126114c21184e29fa701047ed4fd183fe04d40494fcf809e12441e54fcb807e059c04f4fbf8122023c171813a9f7b073478048b7913622da7b7c4330a59349e08e84b293af1bcc3be864f0ead272607a82a385b20a8a4b5c0790fcf1f9c46d87d092533ef4494486d90da10b24b4c85310e124c602089198142114c489c7e5108a21da483c37705e123b61b983a28fab1f7c03d82cb91961f520d1c2cb125a23b40d18343120e0e9a476cff70346244c4768907920e068c3d388eb1fe1244e7f98907859624b47fb81a30f6623b647688fc91d710d42978fd10a5522d67df88ea86bb237445a41a386ba242c0d184370cba3f9c483490b81363f5a1aec1a306ba244c71c82cb12621e1c7e789291ffe24b21aec1a3086a3fe44898fcf0ef20b2c04c8ff111fa32ac496854f06ba060c0c383370f5e035c07b80f505f6)) (q (ReplayFast.packedGroup 6 0x3943f88f251e4646a2098c2990ff604c293fc5f71ee149f635886daa4f70fbc1f98c6ea4f3077c2db52778dfe147c7c25275806a076415e52738e021c0c21c527186d21d5a937c5c31e0149b620680671d3949ae1f784529f173e347c583cea4d31ad4370526786760e92932c06d1ed1498e379875689431a7c351851f094127261a489c8a4c3183c31d525f8dfe1dca926c7df0fba215492683c2a4bb132421c44c18762130292dc7630cbd49661bf8776a4af11c489e52558c061c4c31d525388e244fa928c68d117a22c4443869b8b421a6c253524f8382073c10a41c38386070440a524d80b61f4c42e807900f60f6416787d8a497183c31b44bf80b612f425f5249903220c240ac1eb102a15e2923c05b213e00f41d787d310ba21c403c83d708a604a429f81b3013e3f4c3ef887b10aa1af41e15245899214b2921c4330c714906786881590d6205291fc4330a0148f60348f7ca4771b747dc8390a473153c8705237809605ec054523582a613928adc03b22b548ce3098611246312548585229809a08d42c39228a45f48b44899210a45b00e4915c16f013d483e9078452a45302a41e884fd0c7d489e86c87d0828b20743ee8607044e218c05180a1028a001410c44e1885a3d4c270513d8c7e18e4380913ca44b161c84d52238b0e3d1a910c4330c6d487e27f921d8c26184424784890d55486e79390f2a433436443752178fde21da90ac4c30f9221ba909c18d016948462a2845289833ef430284c0a41f025c43b4f419e820f62903c43b240d483602d909f8072427a902c73909fd450621d803922824812905c85f10e5481602d87d310ba4812904d04509d1481e02d809f0fb61f7c42d82cb240b0f642e59082a407130c431520180760b2c8ad4f418b8a3d02413cf25104d47fe2b083e8a3fb16bc15e51fb85b204ea8fccf25104147de307865ca3eb1fbc43651f3807a111c1f990291fcb3f941e151f18da60a82878d0f1029d47be20f8824a3db1c4c31e51eb83c60a2a8f4c09700f5479e8488199833202fa8f2c00900ed478e2b086aaa3c3200440e91c9a392052a8efc4d1099e46b2462c56503b2071a432c6070f91130642f8864897f130425f803d07e60f5c03c810f07820f0c1eb83d908f2157446251dd8a7606f28edc60710c54536209914ca3b31d8c32c51d7883e3f3a8ead00106f6405a8e9c19b2001474628a84a307cd473e12480b8a39b09148e5c6070429232e03383e911960f9a8e4c00f04293d0e2268f42a38f11ec87f889121d9471638a854709d1470e16386dca383093479651bf8576098a8ddd1bb01c946f628185010d9a1c0435551bb801201e28dcc0c9222546de1c1828ea1ff010c87f51b5912a1c7a8d9c2351eb946c6232849aa35f064c29d9174a35b160c2c586aaa1cf016c01d83f91f7a439c8ad51aba1da44343f78892a353015480e51a7807601548ad87d30fa22004792901ca08f411c04751a583b615a40e351a3880e3f3a8cfc0612122238c8cf51a1857a467e09a905ca33b048425b507983ee41e28cdc7dd1f954666365858ea32f131c8cac4490f91424605f90911ed1464e8a180a4a3231fe4449518f84ba097c15e518d891644fa8c5c19903360af2848c37b212143b629d90eca313132427f51878fa61f7484e44ad895a11c28c2c0d1230712ac238482b90560a528c0c2b10341444e0c784c70295427e0b3911322b53ef6222909e8d3b21fc34e4885a27e10e243ec45f0aba120c2bc889b10f91f660e687d91f7921ee22f84a7090621ec442517f898606340a5917da06206ea8bdc4c3031a435c0a55179826a3e528bbc3b51e9d45d688681bb22e7203c3f6517182660af28b7c139141940760c6901d016945b606480e4a2bf0fc48af516b80be111c0c6815722d302d4793809ea2cf1cfc2498504a2cb089c460516385b204fa8b0c05500f1457e020857322bb450c04f515b825601e28acc5871049455e02280aaa2ab16ac2fe5153846a02ba8a8cfd907891d463a887e0a29f1ce479e51258d9244928a6c5871a4d452e22581970171452607f86d50201451e16b82a0a28b02848a1cfd9078545063ee80a0a27f184c89ec6110d5544ee07f81010daa0a8289cc6d3054d44de064815d1fd944d61ec82430b32196a899c7e510d93d2621c85030c263d22898cec90d56184c21c512f876610e2896c6a9096544ae0f1807aa253183c824510d88964432893c6ab0b4e15b2892c2db0dd5448e068847082130f647ea8f2c8207042400d8102a2433fec8358ff0a23f086c31c511d8b06162c1e38ec90a0a446e3178438a23322bc4358578a22f18dc833c73f0e5a3b2483386aaa22b0dd48115111a2224192889d06b013d44468358ffaa21f05d423d8fd2a21b065c05a510b8fb643d679290f4a21311ec07251079e4e3cb2882c7dd0149438e02490e2a2071ccc35551018e7218da46dc7e30fb61f1c79288daa1ff11ec1e050fda1ea1fa43ee80a2a1f711ac29284b2a1f308d405650f78e2618da385c7db01490de61bc870b0eed3f1e2c28fc690cf15e444d8866a1eb09147964f299e523f42879c44d049a3f42878c805085943be2b78638a1db12f427150eb8fca027a874c6cd0e95439e42d87d0a1cb161c31c446988d20352871c40700ce023a870c7630a55437e064815f0295437615e90db8236) (ReplayFast.packedGroup 6 0x1ac42ec938785a21b72797cf2f239548ee16485df0d6a1e7491d527f8d8e49fa9c2c6af0bbe1b729c1c6bb052d4e0635a8294a6ff0b549bec6cf05414dee3d882e11e794de607a8180a5e71ad497953778d861b9a9bac6cf0e914dce1be87748eb31bcc3ac537186ea0be29b7c3750cb9436686c909c90373fd43ab414f90363c8c10b82130856003c0a7536d912a233a481c099120632ea9b5c2271bf14da637d8758a30f00e402a918700f54d9e16b89eca6cb15bc8ae5105807244129b0c6c926c1243e487814aa6c70dc41d24f298fb63c943f187c71e514d8616d86eca6bf0b6c36482a0900b111c402535d8ee61962487c4230169240e0ab88f926ba240c1a2935f05de243c17882f705621a7c150535f82ae23e49ae8903068a370a9aec15711f210dc10d82270446370c6fc83490c754d6e39d863aa6b3058c6f9535786ea0bc2107c15d02c6365a00ac20f042200526a3c18d031e351a9aac7450c754d4e11380a4a57b0b6495e50fd843e43f29a8c3b5076e4b8a48fc921123e00d29a7c7a31e7923b617087ab11d94a6e1bd808f01224a6c823813503a60af29a6cfd51f794cbe9978514913b1fbc44e534b9eee3db40465349867e0e9a9a3c16f01451d0e3a186aa80b3032c086814a80af015c02c5345817a00d2969c44b25a54d0e355902b07724972826c4c305de4cac007904c88530e2421453418b8629ca99fc2d9053d4cf60e38034a677019c0485339860606f2851c2ef0c1a428a822d04509c94cde21880348323096c932405d80ba064405a5227a44e01e299ac02507560fa2999c44526114cc6205806707d14cbe44e87ef0169201e0228f5c88531c641934427884e0044214932b05de201c996c7c704314cae1778165029d4ca60c681bd101a202c4008f25017202cc211800902954c9e16b829ea64b033c0998104a647091405b52478876491a990c049079d4c7e1638298907b0d8c41e531d83262f627a0c03d10e221bc439885310b60b2c7a083c28a5b111c296531b8812115428f90d4a26b087c050483b8c1e497482f8438900b017c792885b226a02da216c607044a0bbc216883b100a1f1c0a7800f25094c6611b80aea62f01848239002a62b130c0ad814aa62705b4052504d9e46206c0a6904d04254c4601e83fd07814c3e02083c0a61b104c693530b88060f228e8c4bd10d23c9429d910d0326014c8e8452d90b63c9402f9293016a128c296524fa49e3c02984c05b07b14c1e2a68456a60b08b405048b982a622e2981c153013d4c0609084b2a5ff100c1e552fd811e0f9c08c8fbea5f705bc875c4e521d6224a97cc55108a94bde366849aa40b3f7c04f46978e7618fa243c4c90a9e4812240c4870d2e120297ac1111e394bce16386dea5e3236437052ef80aa427a976c04d07a1492602a8441241f483c03c4bef80b60fcc03c405980b220da241c45f09052dee1b992e4963307ac924829890eb203c43a845296030dc40d082b50749036e5bd8b0101ba036c5f74b0196322c02590c3b508712c6658c80e116414bae0ab87faa5d301b41f352e7853220b44679268a5cb0b7c1d252e3823212d2970c2b9056204fa96fc3fd08a54b767d58298a5b70bfc54d52d980920f4296bc44725252dee5808b6901be2dea96ac44108a54b4e0cb9028a5a31cfc39a8ee8946728cc51a83bd14714b1e35986dea0e313dc366874697bb148c1bf877497a3343468c85731a352f3e0bf80a897930fa425a4317862e0c741858bea96a32f3c5e18b4d05fa2d425e1cbcf06020c1c5e84bc197922f0c2e38bc097b30154913807a97ab2f6c2e88bdc974b065c1778ba4979f2d3c5e7831317a908ae963822a97af1cd48384bd3a5a22f645e982fd17ad4b469688bd506122f42968c303062a2f3a967d2cb1d364b361fe8e66a5970fcc1fb8e6ea12b00f484a8cb2a57b03ec95e4113822e044c01a4cb387fa00f403c4c5d888202da4b5c44100aa25ac05b4c5b98b632cc62e52c98e7a141a963c22d1b8d3cc67918f2508963cc2962c80510e94b0e2b983c2a58315fc764515d8082457208ec11d00694afe2d883eaa57b1b541524dad845e36b26e3cdbb0452371a115c22b197d4aee08d8034a5731cd43688506a56f015405948ef8de6498c390889511dd4abe22080b89ccb16c47824cb387fe0fe47324c5b87f60fd42008c5a977f010c1e04b59a55e2efa58bcb590c4a2d7a115c22d045632ca589cb170c4a2c4a8e1c6b52385302e46888bc9793177c2e58c0a8bc317242ee85e117911f1602087c507814ad602a807a80df01bc1f448c9875e2322959c3f718ed3fb67908feca563179c7d052af8bba17842e98bc6a55b3e540494bbf977e17542ef8c08977f2f0c2e88bbea1b3015486c87da8a5b062c29652ab9e06052a954c17525063d5427152a7a5120fbc952c87110a643fa951c4bd087a218a950c7df0fba215443883c108a611cc29a8506a53f017c1ec529d86f6098a8d3c155234d4a1e3ee8f25250e027a94dc11f022a023a94ccf5309d14a5e02291b2a52b05fc11880aea527017c1eb50df8986437a948c40b08ad4a3e4048892a51b0f0444884e2a51700e402a8fd1016a3fc403c8367021a09bc0e588d2a5130fbc9085287800202d2942c60704314a0e01f8175013d4a0602d83d6a353058c3fdc041013d1fc609581550192))) (q (q (ReplayFast.packedGroup 6 0x52be1168df8a95b0bbc0a754ab8cce37ea964c17d259152a606781a0865f0cbc81154a787e6420a06cc0d900f148162219410898b13143e7511382ae481488954a5871e06fa305c60b098a1f22a51c1df0b75444e0ab9112a9431b2c2ca549f916a1d5aa4ec43b2499526e1cd87bea9330b5415e5497887a3beaa4ac06d07d23a7e93281df1d3d524e7ba8590a923002c8e5548f808a30f2947d48d251e437aa45c3af2915224687f8891291948563069214a91b130c23d815f09c5522e26391daa9131e9c133548783a6080a216c4c3085952161b783a2a8e70dbc131539d8c0a4e72818c15928e640c4a285033831e40cc8dc54838bce0faaa40c3af10b612fc3e452f58c0a11143e4488b91164bd23fbd0ff0fee4422a3fc2430cbd4d0e3948735268541360b2904ca49f3c74459924ea53343fc23d816b2532215aa3ec70d05ed51ee0c784c70a2d51e61f383eb0b561082a3bc5b307d551d60ac947385de5022a38c6811bf13dce236810702020b647b9546f82b206faa36c7690e211f0e0bd850481b303643e151198aba44642d0546ba89a3792a34cebf1b26471c75e51bf857246faa33c371067e0e82878c4c721e1519618a9380a0eb0bbc83a8148a8c720748e5546182fe370a98fd0ff1be53eae7d5931ea8bf4844769545d887e10ec75d545b826a0af2a2cc17f0475515e0bc80a8a8ab0adc0d05453822a0af2a28c18f2889513e0be8500a89b37e4a25c6811b69391e33c86671c8d4a76261929c9fcf14fc7f351fd881a229c8fe83e8a8930dd4131544780864f72a22c159201544260ad803d025603248844fe982aa3fa2a21c4c302b6138aa20c25f03360312862c4bd0a7605ac23d90c48a2b063c2638514a53b056421651bda37a10e274fc8e1253a4992638c3710741319e63883f107fe319a638ce9f07e631c2a1fc3fb18ed4fc630793f0a87b151ca1dc38b037950e6030806d083950de12b80c306e20a32a1acf13081216da0ccc069033150ce261816309c950c61da841b122d50be219863aa85b0aec0359090a857095c061542988ca125aa13c0a51fb20f02996c04102c20bbc99680a4a84b088c6e447ffa1fe1ffc86f54238cda19c47794d679c0211ec6b35421846650063a2863ea7df1d14a00941a91970224932825727d2467a044d26504ae238403081f9119602241f483e702423c6a465c1f903fa499412b825311c20ed49ca806111964fcc1f583ab27dd507e0308047283b105c048541b84664d52876c16f21d9506631b843309fd505e2229280a82b088c62b53dda7ba4e8aa09c43d2823131c3e45195897a18348ca540f8fbe0b2c3ed885b0886420c2e29308a81b016c7de540b80c2479aa04c4c7031e053279cc061008e3ce2a03c4e509d2108c1de8452a80b10fc6cf540385f20dd47b454018866140a9ffc04122694ff68c68504a7f710841f453f98d3e1a942c953f780da23849f983eaa117096c307908b21321974145828d0186047c1bf82dd1e354fd630885b6a7e7048415e53f18b56422a8b8c28b051a0b7410350c3a2e2430a9f7c0610136238c04492baa7db1b2c2c953eb882a11629f4c13320b94f9e1e1896927714c7608a813aa14705948514131858a04c280ec155203945ee0ad917aa2ff056c8bf50cd8442433291dc27d24752f0e225931c862f0c5c5e1528988764a2284ac3fd2129481e01c9206a70b105479c5293888e4a4a9c0c2c727014cae261932a884f1e3c9c240138026109a959c039262536b61fa92b28fe300ec3f84bc1845a36b22f0c5e1178145061fc9140a4cf0b54933510f875e443a1e2c04307893cee20a8f3aa7cb0dc4972538b8b824e2a992c04726494a7e223929ea6d30d949b4531f8d6a4c7a934c2c724d140e60af9038a6ff0cf49bf53e38f5e3ffa9f0c04d0795272636789c89fbb04647ee53df95ee2b243c98af89f7b0fc47de53dd92d20f0a996c7e30c1a4cb29edc40908b14f6620685bd224a17ea9ebc2d507514f562058458a7a7193c28b4a07940e1962787c5610bd23c3a8a8c04122a24a0a45cd30f11721fea9e8c3af1fa54f3e02680a881c704ac07153cd880e349a9e5c4111a4d4f2602d8cb2a54b4a9490853c788760fdc98451c782d6471a9e2c2371eb94aa629d84bd25514c0e3f293029e8b017c223934d1e894f0e17386eaa78301242098f38a5fb0114033840b25f94efe0758034a77b13b421c53bb9e0e0a429dcc43d0a6e114a9dbc4730f894e8e21e93a2a76b12f427251ed845a23028f4c43920430edc8104f5987fe07a48f48f58a37305548dc51bb89ca180c8f647f98a8a0ff401e847b025605ac7eb80970ff246ea8b6c15522d94ece2018458a7631b1c37353af900a1f42816c3b3091213ac81651eb848647aa9d6c3b1097a110c3e453ab8cb6197c1bf86170a461dca260c3f909814ea62b783c8a11b013c84653a7881e161c1e651d1889647429d2c049080e0f2a9d1c53f08a54a4e1f99292a65f064c225853b097a4cba9d0c44124214e7e02580a8a3d347a442c539d897a46529cdc3f51f794e661fc8fbca72f104422c539580c242628bac19322e90cd619a9114a7034e047d591c2a1e30bbc30690f0a727046409d47218dee1c829c8c6b70dee189438f538f8d7e0a5a836c15920d94e3628692f485471b5407d82a2a717073c3258f00a713) (ReplayFast.packedGroup 6 0x11cc2b787dd248621c4a70850098ff07f4023821b00820ebc9b58c7f02a63f4c8ae809f08e615bc3ed863f1e4a216c39d834306920a241218f2d2a0e501c08280230126103474d5507888254160c680b898ff31fc6f254079ffe18042fd840d0b324a7c74d51eb84364ff2696c4312a12141263fc21b008231fc0ab915d013e15bc3ee863f10e21cec9d08ff325a934a620683e6990b45944594c7fa80225a69f7856f0a6a0f0c4b492d498b3501c6944c578082316463f8e5518ae34b422094ff251531fe62c8c851bd6086ca839505088201048ae809f0ade1f6c3ef87dd1e4a0b2c43893a1284247ac63f5505a9fe310a642cd1918b3321472a821b0082342c2208c592a0a457404f856f0fb61f7c3ee863f1e4a0b2c43891eb27424b5462985490e723982a82cc3529ff110402081a52a0a4b7a62cce5500ba53fc62c550b8a924b52642d4071bca086c020950729ce542c8ae809f0ade1f74a00863f10e21cec9d092d50a923212a85c21b02a605bc9fe8c3eaa13122c89854e78436110402081a5245e025c96a83c32a0a15bc04f94010fba539aa83c05d188a53fe220805d0082069496a94ff2a0b06a40d99226a80f086c02e8d1b02ae4574a03856f2801025e42888591e4a025c8f5528b813e1f749454e0b80ba382aa81c7450c7947ae95a91eb1fa1540602a92b5088247ac05b53fda802506c3a2858508664ff2a7fcded0882027c3ee928b1889501e020809f0fba21c43f08f530ade086c68d863f0e261cec6888d151a3e150ca0354fd80ba37e2a73d28b187d53960c98820a2f3011c0489179012951fe173813aa71b1664a3f48b3a53e4b5c4108f2d039e3c04459938c9a7b533469e4575857a15d414794d186e61972942c7290f79493e120828a8d3b4d7c2fd457584aa493a02ec2271192538c942869d044e010402e83c310b21f94052816729a24fac6af405d8d3a07f402e856f29a2539480184150ae953969428de4a9a34a1434e805d00c2011c9c28de4a50b1a7402e86670c3b4e546fd45758c020254173931c80bb539c34e805d044e186c1dd841503fa117404a92850aea232202ec22729ca3794113804101421f6c42d8f250fc61f1c3e288c90b7e1a743338d130c3a37ec936805d1bb5533602094d0a97f0e74148541f9196507aa3cc18b10414a169f194c6a49f096415e51b7a742244e48991a8a2cb3cb4325929e80bb111c02f929f25ae470402e910d249d3f96783828a8d3b30f40e0d1650381182e1cc828e8aeb18945684571a1e6367a0e0cdf7044e07048db8459081215c484f805b1bb515c602080a10fbe215416587db10b623242b885750f8a09b430d809d0812376c303805b210601e40f181291fca09043058dfb250a096c0608df501860a3c1cc918a8c17216c1d7844525ea505ca3c948108c2120c305869c9fcb15bc14582910c4a096c5468dfb26f63f928dbc1c10082089c05088c90ade1f7c16587db10b63c941368d1300aa3fc40f191b70bfa166494f8ddb21e616ac6fd51b7808210246ed824f236d07060e094e6a93b02843ee88710fb63c9422094db205206b496a547990b618142229417290221ea0e0c1c11bc94a1602094be9fcb17ec2cc9332838330f411380410cce09b42df80a1293a376c020822701421f7443893a3038201b433383bb1fca3d7c6fd85ab28f2197c2948df49fcb096c6fd48dd85de4a1400781488383379461e80410382110402a822729b63fec49887db1e4a06b405a41a5888221c443788730fba3c94165909d205206948b041c1838216fc1368041044e199c050949d1a1e089c02080a10fba21c43338d1d274616ac68b865f0ec653721b1c39d0519070646e8c6f11ba090c2df80411a86015411394db1ff61f8c3ed87df0f8e3c941658fd1256e1094086824304da472c10b81c106c6234a46ec8dd183e01041218fe491bb090c46e8d129fcb089ca6648dd808211047f288dd014153ee0b3915c98d70fec1f783fd18d553e630c8438a9ef134c21c54f585ce41caa79c6671bc953c620e8458a9df31cc1f98ea4a15f49ec1dd92cf18d13f668578fd9078953b6a7694ef07e231a2a77cc7729db0ffc1f98ea89ec316ac86a806f0cb2281c7b054eb9e4a43cc6fd54e99dca31f49368eaea44f015491354e7844e539646494e38ae637da331c6770cc6384a945c7d30fd24a2aa70c53525a9537e7fd8c3ca2ab10248aa524d8b5a197a8dbc0412499210e264852c864f058405287e3108652f41778243236e0c9aa6ec67d1bf94936223924ca9b73fec8359160a28b15bc8a254d987f63792a6bc6791bed53561138ffa849f113402a87db0fbe3c9416580b5016e093c03c54d385de42caa62c5ab298a01bca618f06a9a31134a67c24d11b7236c05050a588964292a66c441292302843f187db0f8e3c94a4854cb882a1172a48d491016d53262fe8599253d4cee206933aa98f530436586009fcb01042208fd10c4e3f92a62c5ab1d3a17fc03780710dca0af4a61c2590eca197aa60c6010bfe15842ca424f821a0d9c12788d2a93b0104a4e54bf88864932a5ec2ef02c2053c38554bb8fba214c45c54b9844e0282a5bc1dd24e9416638a9058a84f010427f850308e6054ca1354b580c2405c94dd29b200552ce2a98454a31315348c454b18bea10828cbc15d232e1c2a9dac53b2769)) (q (ReplayFast.packedGroup 6 0x37ca096c43b24d5036693a81dd0579025e68980d9012e04b48878c72825b0174136815d0259025e6898097064e0abc1938c2901b2344c0b9824f8ade055c8ae4173843653f41938f47008209b46b18d6b049e48b206ccd1300ba01041d7826d02e60d9c05087c50fbe21541e180d918790d9e0b98d1329fa4bbc144942118ad05ce6898097064e05cc157cc2d008202843ef8855078615bc16587db10b63c943e294db256a0abc0f1836722aa362a1b3cf250ae105ce1938c2900820c9ca7e81730ade0f0c4288f250436344c760874524c215c20b9d4211d81025e0b98c6f06ce05cc020809701421f7c42a83c30f8a0c9c02e83af04da03646c943679a8605ce04b8d131c1630f206cc6bd01421f7c16580d90fb5025e0b981c302e653f404b8367221e379a0b9c09729fa05cc61592ef18af088c61a412d80820ebc0964c2f8ce2315a615c097221e53f40b9896929ce30fa0b9d10f02e635141b381c282e730ac8878173044634aa0b9c21b02e645742b7863f1e8e1ce411195091a5d05ce0b98d0a9857443c68a8367a8420a262b794fa84d70a240d2c2b304d5025e1b394fd064e364c7008c2f0882086c0208c2b012e0f0c2b7863f0e72315c0d2950a9c0325a4617ce01236e30ba700c44129fe3f024b4d4211c0225a27e0c04125153b061118d789a0718fca178e010a05315e1118e609857088c6154367864e340a0e1c2231ca90366a6d805501b24ad2096d15d1fa6027c3ef82cb0fb61af402a918722c2036606c812d03850c9e0208c5729fa344c1938367228a3b0402e93d50f8a010405087df10aa0f0c35e87db10b63c94754929f1e5a073c70691189d833f04a038ec09f83508402080a10fc61f6c3e38f251e463f0472a816d2a213f063e28473088224c429a94190e721524772436798ae01048a28366991f0bbca864367864e344ca7e8c5706ce010405087db18ee3c947918ed102de43cc7718f470466396c445c18d29a50d9e1938d1329fa315c1b390350776508402080a10f8a1f6c23994f108b6421479283b51dca323c445873f0c6613ec27684390052006408390c90201323e31f8f470e7e3f043738a8f0f062a2a445c6370c1e222c02a910d1db1229e590841c9117383464743679d82382c63b432786ce4fac1b394fd1a26315c0208327228a010444588a7209239540b680a50fb607f474d885b253e16642fd8f251e5a090c147937b2382492c7625049808202843ee8871190a4e8475248a7911607f411993650c7e010405087db1e4a216c4538e9b1e5a4a7c121859905124dec2fd48a7990a4122445c1fd008e4cea193cc5700824514a7e836703fa315c4458d3d2842344c02080a10fb6229c30786370e261ce4402804120920c9c72a5049808202843ee887125aa3a8e2a48eae914f01048b588a69a7b18fc31c8f4705220a2c308937b20f5314e2a48ede914f229c31b87391d363ab43388eae914f010405087dd10e21f1423986030c66506429a92d51a7a3a8a445c1fd008e0ed420680670bfa180404988a70b4e16bc3e281c708e6453ca0c8637111610dc0744367a9fa344c62b8c5306ce4f6c02080a10fb631a4792885b1e5a4a7c121859918f63ca6307865a98f7470463d48438a9a210a445d3fd27c64d621b3cc531a26315c9ed804129b61f147fd87db1e4a216c3ef82cb1bb60abe02092b5059e0154223929326122084796810f039a0d9c157910d111509ae158826a98a753f46898c5718a631bc02094db0f8a3fec3ed87df059621541e1856f256a0b3c0f1885b00ba3ca41dd841929923a6a794c6bd1ff61f6c792826d21e63b1430790490486070c79453138d861d2a629d31329fa344c62b8c851c16543c9a7804101421f7c42a83c30ade18dc3078c52a69f543c02080a10fbe21541e1856f088224c463493b72a2618cc62985ab299a1964372934eaa273d1c629c04101421f6c2208c5318a2428c63d4c5398a609346414c53808252f4629550f808202843ef8855078615bc220893126ca4ede63e854318e54c4e68994fd18ae01048a293b72a1e39540ac93130fc61f6c3e38f251e465446177818d2a1a3c0c0a4550f888224c43e2853508e6506439c84411262382c2a48c7ca627010498953b7846605f43a2942f276e1412a86c423084a4152861c0470c7e4dec2fd81df218553ae119863f0e8244f2a70c505145223e43198438a99b16ac32d82810bf54ff6081935f224a4d961198696a6b318dc913c4330a09355621f8d54a10f15bc8434c85808202843ef885507861f7443887db10b63c943e28c8525a941861b6828e9c1b1834a664e0b8082527262bc22318ae370a68cc44b244d315e62b8d1927d637da700c15326c9346610d804104da41847058d191c02457404f856f1e8e310c020824f1c1938061dd815302de086c70092578e8a5084a0d942f0c22459c2c94d19a0c23462705ce0b20c34dac6898c3d04360104830915d013e15bc3ed8f4729d5418610d935902fa4ff263fc54d20c13166921925698af315c62c8c7f29c2396aa84c6711cc1538670594e11d81541e0c69314a9c346dca70817d1da153864b49407a36e3b424b4c04112d2508263fc21b00ba010463f8e55236e3974a03815322ba027c2b787dd0c7e21c496a85491cc21ce472b5407a36e395c10d8041075e055c7e9915d013e) (q (ReplayFast.packedGroup 6 0x3240aa92951b86089483a484f909e05226a2cd451bf13ade1f783fb1d713a864038281202d38067008ecb07e23a82700c3ef07f63ada6caccdf07e2339a6b6d41319c9359e1dc84310c764fb431c4089811232ea6a2c0891a574a5c65d4cf3887e10f4679452981920554878420b82b2333a0fcc63b0c7e18442c940898a5201746fc8d2b202e095c79c808908b634ac02381f907764fac80b8257200602749ca820b295206840c382b5022a44ea695c1f92006062c2948d6111971ffc6f9420b8aae0e7478193650e763e349fc90ba83f307e404493eb0a524dac10d83bb14da1d14a10941b285e15bc30885930da2082a0fccd2b01120eec4659003202e095c81a94a908b64fac83d81f9022a04d46ca41f9808e41740fc82812276412427c810491974e546fd8089206a232c6b04d438ce23ba2536c2231b85232e02083af0c1a465c6fa44f589ea18f22b8c6711bf902260448d2a849f0104429817284173d6c8ae40899a8a086c80b8257041614a41dd80891196105c0fe905d052204d412790c2811315c40448d450a524e540ab8a6d1bca086c2948041272a027c3ef88551a8637dc336931f1ad5350e0fe82910732502a536d4250386359c76045718112066480b825704a6082c1dd85711196105c0fe91a08ae3022403080bf1a8a086c80b825704a6082c294804107764e5404d85710e8a453c0fe94010522506c2b785850732184c1e182a505f2216498183528ae3070c2b88ec08113351410d901704ae082c294804107764e5470080891196105c45081fd20ba3c0c14881350ab21dd4861856f078621544398de51fce114a3bac17d27dd02262948fc128d23f042aa8e01202e095c105852907764e547f38ff3082e37dc0448f0314da1dd46a18ae91ad635b43aa8d649fe71034450845310e21f748d48fcb1ac53f067008d450436405c105852907763f0412b8253272a424420b4fc18e8a07f478185591a0538066a2901704ae094c1058529077601849ca94250386359c76088cb008e105c0fe808d27d2516a6b3c43f0ae24a946f9457182ce45742b785709a8b3fcc6a2820b0a520eec20b80891196359c1198fc122a9359e04e815703021f148ae8a2708e638042ea8d66a0f708cc83d4ff39a8a14a402093951bca02843ee887127463b643368edc9a8b405c12b8529008207f46a28ff304663f04148839922aa45148615155813a055c0c18a289fe735140cc820b081a07f480b825704a614a49ca91a105e202741368de502ae06043e28a2f22ba28a423982831462380415e91550ab628dc2a28ff2a2ab15bc51387790dca17ec51e85bd27121a8446c82a71f4622945164e0191f61324a704d45841610340fe8529272a22846a28f031c0135160fe901704ae094c6a28d89a7d246826a2d3950a52082c20688a11bca35146c487390082027405081812541453e3a284c9082e0ed421c86110c2616dc17c83eb0a4212ac27f849d0daa4fcc1cc834ca12323840d082b527ee3d9c2db85672a0541ee0be9256a09347c49be863e9f83018405f901704ae094c105852907764e5404d84c90e8a509c2908fc1082e0ed41f593f508713f063a282330a5201042068d3d0522506c2b785850732184c1e182f910b21f94052815306a6141415280fb20b93ce60cc919e98a713242a78c529e2f18cc396873f23d13c0e11994be9227244c944436384660d8a705c115034138066f28d898e8624c26a2cfe712611eee33686831c25082e3dd8529272a3514044820b1bee2b342e085c715963e345674d458f7614a41dd9395283e37dc6f28a671a8619b46b54d4382ce17548ae4d2f8baa37da695c52929f9314e39c94268f7714a402e901704a637e40fe80610122007c04a8f39272a026c05f81151a8604ec97494f48a530fb422c94d91bee0fb40308f3903fa0254695852904660a441cc8d888a5334ac1f681fd012a049c79c80410776405c12b8d2f11c24ba40c5811502760e6417382d92982531c14886a30d3e086c25985210a520be43dd834f02a602943f0880f1bca06ec2a48dfc8e8714fc62947318e621d0a695c3ed03fa025479c809d1a8a34ac4708241022a04ec16f82909b2b01848484d938e921a8430c4d2b87da07f404a8f391a560fb4129806103fa025479c939520e60b9c6c4c13b022a02fa6a2c3ed00c207f4048801f012a3ce404d8d2f11c24ba46a1c11502760b7c17382910c0218c421c846b0a4e12ca695c0611a5534be6f283ef1bb534ae062828f022a3c5a5c0c3ed08b12dfe5bf85c7170130be3f487eb10a60b2c85c83c288571b4424b86a90b2505360a4814d001e10ac10c4c2b868a04124b4c47b1da522e6421854d0fb6214445c413d856604f2193c18d1e064c5204bc0971bed0abe1118e5a8513019c20583e682e70f0c2b7863e812f025c9f583271a260a240b98d93236e358a144cd13012e53f415782891bca010405087df10aa0f0c2b787dd10e21f1423992d50a6a506439c804101421f7443892d5190a01cc2a494e91c1a3baa144c9690386086c14494008ae3086c2b849698512086c4b485719e8e18fca128739185d0abea7e80971a260c9c02082af01421f6c2b88e0d1b2a183c93688051b1115c602080a10fbe21541e1856f0fba21c43e2847325aa14d41b3d4190e7215246d042af9d8225a46af4173a21e) (ReplayFast.packedGroup 6 0xec4044809b183215143338c1b0b0e0f44239848d092a183489f86370e26138425d912e8907022484d858726050bb60b98089186e05cc17691610112120c4898c3e85db05cc06a808903860bb461b9389182e131402e8c450cda41eca0a44c5888a13143368c60898b24c42a4853f0cda32346488c53190d0bb60e1817301123e6c04480d502e6070c17684c523d2315c0be91ea898b026c04480d502e6070c1768445090613142ce8d2d189d167649885350a9214fc3ba8e6118a63152262c445011205b405187dd10e2114c3388535233e1f148ae84730ade506439c8c48890705cc8f444618b0a4b02176c2ed06cf022462242ed81123e6c0448c1500ba30da0e1d16102e7070c06a804b2366232c7bc817305da199c1fb844528be21bc92290a31cb90bb672a8f79088a0ec46f6929d1bcd092e83a9210838703542228de507ee0bb465d922f0cda070c1258ed08387379465d83f701aa0bb4027826d08c2161c1e8848d03860d9a230cde5085b199c6fc4367a9d6370a176cde502e60bb43368e7c85db03540b98de505da0fdc222809b19aa48bc1b38d2d1ba10d9e6f2817319aa05cc1fb826d038636fa176c6671cfd092e1e9808923ad085e1d9817d1f9e447484d41c38c1a016c222803904464acc3f187db0fbe1f1c42d82cb24f64c2403c859f0252234c12582ed042d05ce06a81c302e6070602588ca82e7070c306803d07e6035422283b1085a0704119817306ce118465e4173807a05f43a2817310a221543e4887309763fe496f41c187e6022426284831226070470144c5807a0fcc26a928b08c3491c3ee902e885b183422283b1197210b42308de6885b03540e18cb9007a0fcc0be842d04661d14127885d281a05cc42c87e5014247ac6f5442d87e60eec044842d038237b2216c42d19c1118698f922c838703540e18f79009646cc230860d07e611141d884c5242221c4437887310a6218c42d82cb097d13163338e0288c3070c06a804b23660eec9a741c388c2070c24189131a7a088c6e244838c1a11141b38cbc8387183422283b11caa32e40e192b30fb61f7c42d87c90596215425f8de686cf0fcc1b3921088c313542308cbb14da34f2230c4d50c1a00f41f9805b01aa035c22283b11caa32e40b68fd30ff645743ed87df0d7a216c3e482cb2612505c23080790b3a120c0948879098a21ea69ec03d07e602843ee924681ab379406a8ff2988719b462140d59bca4a6404480d529e634f49a28c3721f231129a2d3451ab643e46b4534587ee016c222915b059621cc90892459ba241be87c8e029a7b022469e8c291a7a37941f780d5011230fc6ffc545112134f66f294f301aa4a6469e83ef088a358c908860d06cf21c4437836710e534f602d83ef07760f4c09587f722b642543e882cb0ade216c43993c7274616640448e031bfe08d40cc906f286e3c1a3ebd0bf015a14a6118818486cf214c165948081ab379404480d507ee30f206ad12d2532379406a866706ce356c9148d9c86cf4a646f280d50cce016c1e9803d06ce21c44398853059635a41e1807b046a15bc0f18d3c86cf379401e929901aa199c02d84450c82026c22993a30a6a0d9c3e9885d00f6505c0f184a31ad208d47ae828b0522007c12982571aca13240cc852b0872184c7be877086cf14d401e885326220f0c239856f06ce35a206acde500b64a642228641013604ac8ad87d10fae0b2c42d880f10e6505c33384532746128c29a8529076642fc026922902a638242648199248a14ac897818b03361c1c30c81b90d5215ac1c180d51e0e4d14147452982560224294538987de0fd4630535988e64f829a7c42d1bd94c7e3ed87df10b61f241658855097d4c763a2824e991b199c3368c8ca62b1c4c27453038cce31e28cfc08924ae467c62f52cb8e725062952c56f28314a666f28089187a32ec1fb920d1ac14a4e39c863ea517199c674527b80b64e62935cec90a9e13fc3de84890ebe1aaa58ecb1d0c4a2c6a92bd21118e547a60448c16a3430604283519f8766022404d919f08a64e8c29a8c7518fa132439c912f09fe184424784892261467e1f68dad18fa161c39c83c9243a18da8cbc5870791231e0c788c6a2c30224637515587ee48328a7c3f3241944ee959906b22b534b63a2817d04665004a0d942f0afe1614696452987a604e420c92cb143510b62948dcf2276012c7bc88cb1efe054c6f98dc3088a0ec4216513ba25a0fcc02e8cbaa25b022461e50598986056c82c44c180b61114260509185a207aa30ec71b09d114a630e90911b9e379465d8d6108b6022461e85290fee37ca294c44507624a542a68dc30a5237d2878c71b2531430e36782a6a12302241f6909108b249ea848c3ed08b239ba30ec0890c3a017462f920d1afd18760448dcf07e630f2044c0890c3941d6851886ea093131c0c781570892444c04f80110fb621a4a0986450a2d40be0ab809e9eb70eac0e3912d07d53a862b186190d3e163a044c0891d423d6c6e74ea19bca3a847f9c66d1bed3f0604682b326393d6e024841129693ce61138cb48233046425b4ecb845e36fa75cc2231b7d3a8604480612782373a6a2c03f1ab5232e1189456811302244659017100e094c12b82811b11232e9ca8d45119637ea6a2c08907da3a8481748cb811235846a286052002405c0c582431196))))) (q (q (q (ReplayFast.packedGroup 6 0x53860278f28a9b7055ca6d4e0ba5c2382aa6dcf310fb64baaa6cd11d213544de89b8f219e424b4aa69d21d25d9483e02d920ea55311ec954539f846e4e7a5d2cba51cc1533e45888bca723302c347484d8f2e0c0c1c8884d2721533635286a709720aec2de472585ae4df2391c7230d261c927e2c6571ecd2fb616b82bc863f179c7b2431d97da0c1418f831d16ed2fb67e28b6706462fb27e2c30d06162daa7dcc31f061a2faa4c1c6b51f8a470a4b7c3911f72470a4b6c96d04f209c44b7496d92da09cc4c154c985fe0c641888beca98f0acc15d813ea42f4e8c90b910ca96b012420380670125481661a917d83d237da6bdc16f02ce35ea62ac18f22f9232e1848c5482e705cc4654d678766359a723c3b1240931ae3408e4698cf31ac633543583be50d2903c401240d461626791849a8b01046a2442785a2109a844c447211144761d9911c9e830ffc7a052479226491a867c221219d52763838438a6e72f749b980c2a92311e488c5481891a423a459cf2510b622caa3fc18d2433110402a921925bd51a602f87630213197432c82430b320422a32c44b1e4a1f24006910ca2fb46e429f8155025645f2a31c5511cb147f603391fca5eb0ec497a50a182c611340c690a10fb648ac000800322f5517e94f85c1078532161f78c84864f21c4193886e97af15fc5eb545b809a3ca2a2bc5b123d1513e20294c49fcb4264034825b286e3f92a1fc039293948f684c80c1247950967ed80171e51483e21d83f7241d507e354858ea833281c13054158cb2281c82f5413809a4e9a031c06500c60254a3f9072a8231aa4350849aa81b3d8c9d890aca8171244a04c04f25fd501e2048454a7fb103c7e751cf889a473a03ec3ff00f94fde11394cea7eb0ae413053ef84fa29729f4ca8d0c4a2a1a713ce271d223a643428e229c4f4fa471086771c4d4fa633f867b1d294f8e29687da9b8f006c011809097832f046e353df88f635829dbc22d1c054e666d18262a72b538c6fc539399aa089c73f4c03a7be1e0c3c5877d18054e2670d8e2f08f635c29a7c28505ba52129a2ccb50ae632fa5f2cbe517b617345f34827848a209c99151af82d646ba8cdd19b0fd14cf632981df090546ae876816f2356224c000932d8fca48aa995d3cd080e019c8ff91f89f53059c7d48fcaa63f15bc9765303845a0914a4852f188ca0f9a960c3ed25f14aee11b8bcea5675114406880b064f20047928326a54f487489752a180ce0fa47878090a5331534a27528b802e01c47b283cca50f1044983528582f23dfa92bc82310d9478e1ce87bc8b23165c2c883d0a27b133c26884330ec6498431c86590e66478a81fc09927c240fc89e5245846e1cec93051f9a79a43449d248678a9a13243a2817d0a05157e2af86230dea219a8f5c0390149053e177814f107e0c928d8c1db0ad216e2855c0a30fc61f8445b8f531d8f42ac3164c0d8112025a41ec83d25e1301636391b097ff177c8e14bfd85c21b143da86ea96db1e4ca324b5185be4e4a18bcb51062e2db45b382ff16d12db6188830516d914f629e8bff17fa1e2c6064bff8f121e84602453d8f3a1e6c3c18bfe822f045408b80be8a7314e476b85371d8d14e629c853d1d793afe76f8ebf0a863b3a8f4c6110ad904f615d813c88d3046c0778468a3af518c3f4519f87e23d128b0c1c725760af289ec3b324b9368e7b4837b017d32b66568cef02ce368a656c16b02de32b2899c51b0871444e39c9260a0f70fdc21d922ea0eb1b1c375505594ca09d452f5049843e4d1a411c809104641520a2c37306da1c42003c7dd2972001c0a24251821e0942817c06d07d1052e400814a9ff3001479f4fd188823f427e9c21f1c193e6e307925c9f1f058c8ae4ab984060232556c08928d52a765568a9d05fa2ae2794c587080a0f326f6c73b047137ae3bb87b69b5b021404080349a7b01048ae80a102a64a82696c5870c6d209e413827e99c313242824cb988764a9a648c045278932361fb915a941f2a6c5558309158d221e438928710dd187e44784410a8a056c26188630c3e139237ec12b141d14561118e0c895347e43ed40cd880a465a065c4c7031e14fc21e80392092444c0ab8011019a032c84e87db0fc21f7479188692822203c43894090a2a145c37e81bd27460d643c5875707ee23c444384a8990f012c8d94c5784b63ca247ac2fd11ea22925becb7d06122db262ac6bb0e41314e5178a2d05fa28c2627c2370151310e064917a9837010411180a5265a1f6c0078f232655306689e873f0c7d305603683b501364ba41f4846d0b5e4cf25ebc585226105ce1fe817291a7100476848cba87e317a270c4af0956169c2d784e090f70ff402e48798fb646a20ddc80b037518760b8861c8eeb1cac2ce459f82ae131c8898449013e0044899459d8f821ef43728767057913867be854f17ae1aac3af9284898b3e3c28244838ace16da0e1c4b3024223820b9c4011cf9035606a808902e6070c7bc804b1196120c22283b118e64a746284483809646cc1b342ed811230fa0e1c17301aa022417681c307da45846d680890cce120c2c38c788907013c1e641c385da05cc06a80890386310c02784450112120c2628667188a161c1e8925708e621c43ee888f09c2086c31f871318ae055c9b293b709d230fa270d347187d13162228483009e) (ReplayFast.packedGroup 6 0xd76447835d1d8d1c0e1778e5c8e03151c2a08ece8db31a7c35285948d271ed42ab456b8066071c35486a50ad653da2cbc6a90d42125a2c8c5cb0b822eea1bac5cb178d0d869c886dc84a3177c2e385d1178907d660586dc81db012c7bc81c12366035c04c80ed1f2607d41b08250852717b47e442518e9a09b414983750e9e0944495927286eb1b0c3678aa485271d343bc82c105261d3c36586c315662bac45282fd1f3e4e3a149c2c10e9a1de41ba88a505fa212c417829286eb2444939411f8c92047a1b0c1f507063de40e0804b23661d343bc8f93015609b406b809906c20a3c2c8837514c63eac5ff45919f260b342c8835906be2a6455b86cf0dfe1d3a2c8c74d0ef2113c2c88a61121a177c2cb874f0d461ab435086dd11aa22fc34786410c32116c21c855109a5165e48692728b231b643a68779089e03d4367874f0d4a1bc438187010dfe10e422c83b5004e0ecc4998901011a16542ef88a70bf6047c1c0c6411e250dd6166837486c3070439281f5059a3de402591b30e9a1de47c9826d01ae0d842df85d10b2e2abc55083758d6a23d21b0c1c10e4a012c7ae828103ea0b347bc91b30e9a1de47c9826d089e035c1b083750f4a1bfc22e874f0bde1ab436e88d91f460e044528a9121522a8a1c0ca9321522ac21bac2cd06ea0e044c182fd156e193c54943819522193c55443758d1e22f445d88d11fea1b748e18693152249c4554436183821c940fa83831ef2012c8d9874d0db20b343bc826d089e165c1b087bf06ea1a3c45e88d10dba470c3588aa086eb3de40e0804b23661d342a880990c820dd41da92730e9e1a8c35084d329f10dd67bc81c1009646cc3a685510e4a3d7414081f507063e4c04c845906ea10741d992730b210dd60448411033e0e04471949326490d86479874c83eb3de40e0804b23661d343bc8f5d04da113c0fa8281050e1c9454a8a9b06c22b141ba91c311aa22fc347864f11e62b221bac5bf0ba2165c56041f59ef2070402591b30e9a3e4c7ae844f06ea07d415f82d105864df455287b115350dd63a6877904da299453187a705061ec453b8a5f14e60d9437d864f023e16fc2e8859714dd07d67bc81c1009646cc3a687791f2602ac136809903ea2aac1478361158a177c1ba88cd1fea20f4479c7a508b520f648a8779089e2b243df83650df6154408f8649158646949b4846d157a1444526819f06f602f4a54803488db11b401a83e3024612da1bac5df17fe1b7454d86b301fa2aea1b0c74d04a31ebc22d41f59ef2070402591b30e9a1ecc22d411f8eae1a3c45f88f2821701cc09f40ed80963d747bc81c104da2c6457a810b01da1de43c1879d0f362be45638ae705ea0dcc1418287156a0e9454b8a7506c20ad40e5916082170b341688ac7050e29d2076d06127b616fc58c8af5009602ac7ae81c104da113c93388cd11aa22fc347864101da2b1c1418287152e29d41ba90a90c9e072c55a8af315f20d841b988370216094452c811f02221ddca668ae081db09b422790610b7e012c0558b1915ea499c46a88bf0d1e23647d18819119a3d740e080ed15e6192c3248a9715f20a0417a8a75156a07344528359106e07bc5538129107903b6136844f20c216fc02580ab16322bd493388d5117e1a3c32088d91f464f6c7ae81c103ea2a5c1408f1306ea1a8455a88a506b22a9c1c880f50542288415881ab01d907d61c1864104da090c327828f15f207d40fd82f50b7a2ad435088a52a15418658c8af5009602ac7ae91b304da026422c906114ea0a041438a97158e0b343ce950f0ba2171c5768af3028215840eb84030b71543e497844f21522bcc0eb926711aa22fc34786410c9e16ec2db848315f2102c35284391f0e116c28d8776a4cf1b748e186b3154e03f456d50a9839e192c854516184a2296408f8556a1531a3c45e88b111a2168434a86dca0c32c648548af481db03b452c437585e20dd483050a98bbe37da7b8c5db1bed2c6622c81c126be2a9c13680d71ee217c458c86bf15d93dc60e0935f154e012c7ae91b304da113c06b90a914ea0a041438a97158e0b047b88af30c963e3457685c1271622bc456882d11764e3c1c5868e9ee30b940eb820708163f243508f70a15337dc85485d515d942a636290a90b962bca58cc5bf0bee17ac53a8af30586073458c483d81ea288208fc04b03820bc455a892f01563d7404c845b08b2154408f8ac705de39843c5879d15f22bd489987071eee1dc432a828e823f0a0c143926725ca0e9454b8a75154e288415f82e10396043457a86b50bbe20f2076c04b05f60bc455a892f01560264a878ac705fa2a9c076811f034206748b0806b017a2fb41475161813200d47b481d9038e116c2b5851d0871047e15a82bb023e0a843509160aa1f3d7413682fb01320a0c1438a9714ea072c1b08251023e543c7b49011033d09460d0819d08b602c42a885230a424d8c9f28af915c20afc510864f04a1543e49782fb056a0aec08f83a522c22b1c35082fd2a170a84553539f82f24e7aa84c2b7056208027acc03d1eb122161d991df1109208e4118892a743477c921432788820c9c9d050458a8a41149d054ff8c1e44baa7dc04f076610449e583cb0da2477c2468884a9eb197432c81df0b7153a6264909b09220ecc94c9189225e1b2c939862f0e91539e02791ad0799)) (q (ReplayFast.packedGroup 6 0x28dc512850f14812b5636d88b526d1296e16c82a3045e17144a58a5b074e1ecc56a81532932455c9704ad582a641b4913865d15aa47c48804ad595aa056470b866902ae334256ac1591cb9296e1518bcb02a6141c52881591b8929460a98ad516ad14463c88ed68a1b14442868a5b0a162942286c50d0a1e2b8a4a5c36f29311a7605f82608aeb088ca5e453986e206821bac36f03ba5262185c5391d7d08be16c933f054647c4856937f26be2e345e6869d045e0fb4185826d05e615d47be81c9027e01cc044808b0106178c4a585fb0982076c59b837522c210dc31b494b81122e3c606894b199d2cce03894768aeb4f9416c82a10d464cfc15191f1215a4dfc9af80f9171a2f3434e822f07da0c2c5db857501622dec59992e525c2022c5c4841526764b8c59a855919c2156a5c4ce95181a33ea59acb350a6233d404b8e8e96671e3c5c44575845e4f9416c82a10d421a8c99f82a323e242b49bf935f01f22e345e6869d07da0c2c5f385c529324b84044808b16662f9420a933b27b22dcc2ac92e30aea10cc2994be7856e4b925f2cd3b012e32725dbd35f176d04f607580f905060dbc09e4bb7971a1a7451e4b8d81ea4cfa599c0891936303469a469d9666054c5c6869d0616082a09ec2d9293204f4a5b828a971b02a407c933e8d3b2e3416c91f10d392e3616c8bb68d3b1a745998b8c97b703ac09d4b3382a60a8c5e58bcd20da2ccc2824bcd9efe4cfa599c42f17960a1c4818153045e0c2c15182d90a0e132409f85d30276455c8b0820b1e7647c49af8559166617ea5e5c2d926f92cce5c58f7c92972ccc64d4481889a18149fb430d9cfe3b2c65a422f86160bcc15182d921921b3c36486d3267e03e407a83cf045e3de45e58bcd09020a1c5148a2f061a28fa240c4d501ae289c51a8a33147a28fc213894b09012f569b6871c979b2f341438601146639325e6c63f1cba4fa43138a389797082c3008bb783fa04fa5d7cf070c012e4656f813e845f432436982a3267e03e41e780f50d921b3c5c88601050e3c1c31f80a906e60e5c8368a33045d2e461858df695bf238c8bc451195d22b7c2888a52971f39345998d34971b130414547198dd64dec3da85068417055c105422f8e9a08bc5c487191c9e397238cc7190e2e3a1a5c4cb9d0f062e82117c74d1cc23a2474c822f19b92dce5b987950efa2e3a5b9cb9d0f362e325b7c15902b6398a5a2cc67171239ac1fb8e7296670bbc0c68b3295e32bc42ef85c716852bc65a285cb17312b3631d942f24a5178e1b8819c8ba7020c09f45cf96de17345b945c988e21c4435545c586e65262260c36f03be5262191c56f0ba23bc2185c90305b20a84350933f01ea4dfc9af91f10b7e0bcc26094991efa0dcc5db85c9175e0c8c2e28bf51722303c6088c1306161dec73045c58b9e2baa191c3231cc2174c2e293408ba72bc42ec8bcb0ef62f322e4c2d905421a8499f935f23e216fc10385e30116174c56685c90bba303a566cc090b8e301a2e9c5c10ba62b325dbc2d905421a849af91f1267e16fc5db8287040e022c5ea85e317ca17042eb8be88bc70b6410380810b720ed42f14bb7a67e0b6415086a126be47c42df8251175f16e41da8b5907c2178e8d291608bb7176c5f38baf0bc62f6a2edca810bb62972260c2d9267e03d407580f926fe4d7c8f882a309822eec5c5825086472edc1868323167e17645ba4bb7976e0c2c5a385d917392ede5fb85c5176d173e2e78a6e9717076c5c544c1856e10bc21885051e220a1478d88e30c6e196c1da84c102b223ea788c25103be10c431b83749de325f42ea89f886eb3dfc92742f385b20db417982a084a309447888375181d2e2e0f091609713319c6304ad589be137456a4b398cce3bc259bc94512ae25744ad86b91f6108be117871b16bd2cd659a8b37171214445c74b378a1e14345c54b35966e2cd42858b38a36b01ac05f42f38d3e0bca8cacb57146e136451a4b57947e2b6c26d8ae696ab0f7c25a41d585a2220a0e8cb5716be13645aa413d85b20af4471813d03aa07448b0c0f9277d2eee0ea8bbaa2870fb49ac41bb831a3cc40dd4f6f88064bfc22bc4f908ad195621985331ede19541be85510ee142a630b843891274cb44494897832612f422085450fd2225c9e980b8a0c31544821503d8a4a196268cc1931a313c9e793910c9f57503c8ae4f9f888e4b5ca3484a30866438245cc4c91171190e32193089e9f281c92f4ccf812e333a763c03d22863fea6e4c60f0182096c62b92b10186197407986368213017c223810897ff1b9c7b186c30c6d2f1e916816f2079187e220818d22f602d4008861f0fd12f1641092d70a1a114a1dfc4d9077d2eee0e88034963313dc24c4af58d62174436e43698c9e1e0c1b486dd116a1d6a579c26d056a0aec1d0820120a92b86383876e9583132439c84870a0611cc0a993d0957b0ebc8ca426983a609a255dc40318d12ade1ff805c95630fbc02e4aaf81363d3a554c40f08b12a9639c8d2c954715149049210896f238405f8069096d2a8627d83430e992a6e35a91c3236a233a549cdb722fa30fa46ec801103a2372076ca9301da2a6c38d8f791be52a6e02591b31bf12a4e0e08dc295230ed41d9841c898339746e28dc9186a370426184c091eb0bbc6df48f3892a4bb241ec565038d20be35486a509a5) (ReplayFast.packedGroup 6 0x1b4c19c833b05b203e407584dd01320f3c0e2813e89bb137408cc0f50f5a0e5407d833906760cf416c92270a9e04fc9aa80f5067a0cec4a5922701d603e404386d305b2071476481190b1d137e1e5859285e74d4417944dd81ea0ce419d8ce302ae28a2262ccbd043e36da1e7d39f279e16521bac15719ad0d5e1b7837524e90bce1d983b9159a16520fbc3730f560ea20afc1f702bd08be0ab822e82bf335c0af8ca4827b021c5ab813c810f4af40434195968a319c62d408781ea0cec19c8087032a47ec07c83cf05e602a465a815b14650bce8fd80f901ea0654288426f808a02a20fbc16f02ce3602073c03f01cd065616c813f010e4c8407a833d06760ce40ca81f70ea205bc51f8a39146618ac73f41f7951a28a426f8a8283a30fcc02e4195832a021c07a833906520cf417d87210bae2a2c5438a8d0f1e2a2c2e4936d24f90656043813d8d9203d416c93610dd60e5409d813f293207dc8bc4087898a1d4407a833906760ca419e82fb05b204f436486eb26c21de41ce87b50f5617ac04380a9032a2acc0e88a87151a29f45478a890d6e0d9432488ee832b02a4461408785b203e40438136827b0b6409f84dd0b52131407a833906760cf416c808b010e02a413781d10ab604ec20a819505161304128850d128e252409e419585b20ea41ab837106e60dbc0ca426f89ba09bc262875101ea0ce419e82f327d238f2179c5a909ba021c45a84c50ea203d419c833b067a25b42ad82f292db0fb4a7e93cb1ba122d607a851186720cec05484c519c5137613785a9098a03d419c833b0a2213748b180870152338c390c4c50ea2089c7014511898a1d4407a833905b204fc2ad808b100e10547cb828b0982294226ec0f506760cf418541d183a213743908be289bb137c26e8bde85e72a34545830b0a222a12137c26d0b5213143a880f506720cec194833d05b204ec09f83a901f2022c1ab837106e60dbc054819505e622d4185855b04de10544b68b89145525b626f850d0ba22b5a137ca7504de2a5a45ad3b7197906565458a5d0bbe06520d4ca85145206a452245a9898a03d416c813f0116020c2d488b491870c2c65e48b586760cf41858df28e43136c5f045c9951a29f454586af0e4116a607a82d902760e541ce87ad0b52294407a829d01d603e419c8329067a1304a4c81db0ad2174c3889021116916a607a829d01d603e419c8329067a17ec26094990b52076c2b485d30b924d4445acb8b0e3325b40d145d3886e4cda2b4c435085e00d2262c0f506760ca419e82d9116a03ec913916312961314520842f099613342648f091f0a47ec07c80eb053a1c6452d8395159e022c2e985fb006a15a44614acf8c023c6c2fc4a5b85b222d407d916323f603d419d829d0e3229042648539099a3e14262833917060cf496c87510ab210548018a5b03fa2b3c6a38a44959f3e5ca578cb515a22b4c661877b15d62b641de8ace95a72bbc56e83bd15a52b4656d8aed077a2b4252dc559082a1802520c0f5067a03ec19d8504832b29e45468a8b148a2a3c52e86af0ef606522edc3710bb60672471d36b1975046607a829d01d603e4194833d05b207148fe81190b91131616c8bdb0989176e04483a8898b22d407a833b067a176c471854d1e1211ac26248e385b203d419e833b116a03ec4a585db26a22d4407c8a4126c2458c96c88e314b604642ac8067072a00d4a4c81db14a1296e2a78df714b609441ef841691c70b6407a833d067603ec4a585db26a22d4407c8a4126c20e4ca4c8b8b14a1176e45a80fb01ea0cec19e85db06e61eb4471854d20be1412471c0f5116a176c1b9833b22c60b643d683a911c6171419e80fb12964b6416c8f95027645e420b83b517160faa2edc0f505b22b8c2ed4b83808a2f3a571c29d0275296e1d482b704062d622edc0f5067a0cec07d894b22c64b64913875106720ca416c88c307720a9407c92370e3229040e2839314b6020c0338df70bb62acc9a28cb51b2a2b2a559d4af1f2d296e1dc80350ad229461288df6838b0ee4a4c8f95038a00d2520cbbb29320e4c101494b886a1412461cec90b9122d607a833b067a4af42834759838e458207dc2d901f604ea3a8c0f506720cf431f450d82b6230a185ca5123290bce51e8ab30286295a117cca702be338a0bac30b0a1a08bc51b40e782ea4a0c3a880e6845f294476740f5845e0b6407a82b707410a8e4848273120103d615185bf26c20a8c11780f50b7e0b6410140f5854603d49bc8a5b21961762151c2d90eb21b3c45a82f301ea4de452d82a3146a1acc51e48b58f621baa327c64f24e10bce11787591482252c07a937914b652641b885c505e628dc57188b5145d29063d983a69297296c07a9379147922d656a8a408eb34d7c2e28759045e1edc1d3475981ea4de452d94991296171411782f3074e1de43da8a2b05b20a8c1ab91f1171e2e545cb8b831726275c35c88b4832b072c1689387119a3fd441b81950eb12e5616c835723e22e3c52089d711e2234493e8a3c971f2ddc5d08b65172a2e7437d864f0eae23c4468927c95ab1e1456a4b8d947e29043bd8a3c971309bc5134b578be24d8235cc6b30d722e7245ac8b50db503d607a8f7923f52cde16892c6966b177c9c340f581ea3dfc8fd45d9947228f42ec8a2681eb03d40c245d795022a2c2eb8a8695c7))) (q (q (ReplayFast.packedGroup 6 0x2cde393873320412cd6397874120412bc621d83f724212bbe15b82b104112bb610d90ee95c701043a293550c6e086c8a24adf8a4e4c0256ec1cb04e64242328c1cf0ca23c0256dc60f17fd218e447886324aa139256cc23501512b5e38a8a2095a700f402d8ad180f6172c9e341c58c0a1104113824d11b6001400081c523952b3e23993a8959b086c7064ac18fba412255ad22b1cad2ace28b82430ea61972553c04925412a5e34386791c2e4a5c72e4a83825635e253ec86f1e4a4c8a292c46b0a4a134a52dc2dd03a60802522c33f074929067f692d28297052c3f4452d87de214442a852d10e614d40964a3f899e10e238cc5850e3218ea519c43322ce4632515c54f1581157e35b855e944b368c0d0496d80aa3d62038c0710b660fa24a5c67522324f1a4a3c56f220123be02a92b50fce3d0a089c113027513ce27c84f309fa40ea473c60f2835018e0fe806327812396247902c918b4f2c2b091f8918706841bf865f116b19742b385b8910b116c22c825b24ca3722418c05b275e01ea3e7c40f07991d6610f8ff922691d4602783d1230a03ea390c42125d11c6639786aa8df3289c13e8a308c133fd437c87cf0c121d5a35cc7a324bd17fe17087b520e9178e1b9905e8bc30dec86e45d786f6514a242c45f01be12122e4c6c7278517161a48fa48b530ce480f41238d920b6c152411d824604722c7c89b10610cde19b90228acb07f499d451188e64c7a286c0ad28b242fa260c17f26310f8e27b8496879f0fcc9844393819245fa1abc605089a21b219ec157031a2892194d1a722861fc2185c5ef08b10bce03693fa84df017c9cd41f984c6030a050c039014241aca5341f3880620920e2cf1f18b906a63e987dd226905d655382fd156904f67ed8017080a435430b83cb079a119484740fb8b16221207ac0552129021e292905e810302048b1408595ca2b9c3bd8ae880cb0194048408181ea02041ca80870da60ce419e82d901f2240c7ca808481f30ee421885c881d710542088592810b0b6404389ed01d603e401a8565257a03ec07a8081259202141ce833906760cf43ac81d91ed2178c18584c50351021607a8339067609ba041c7112041020616c808713da03ac07c92bd010203ec09e86d301ea0ce419d833d010a0e4c0ba80830bfe52647ca81db0ba60f2c31d85d6810705d407a82d9067a0cec19c80870da604f407d808113da4af407c80eb010a020c209828b03e6174c0e285a883e700ac019835682eb03d419d82d9010e27b4075833d06721b4c09e80fb01024af407c808502ea020c14588c506721b4c19e85d3038a18ec2c741c58726240c0e2417587262b7c4f640858a0e0ea415b837306de0bcc38c8085098205d404180671f4217842868b7306163bca0bac2b70ea1021615b808501061c82042c5ff0ac20f8c8fb933b20e5020604386d301ea0ce419e82d926ce0214045808103e64af407583cb023217a40fe83a902ea165431d883d0ba505d61b880f506760cf407d92bd0a0e171422e86a9179214c40ba411983f2050207dc0f506760cf416c80fb02320ca41e786b90a211d461798721907a00d2288c5050a2107ce15b81f307511ae635c808706524d9c07580f905b20f3c07d86d301ea10d42178bbb079616542b294991b5a0e4ca8446b981ea0cf419d833901f60b6408c832909ba0f3c288c4590ab50ca616c813b023203ec04386d301ea0ce419d833d05b20ca409f80830a2218ac2ad8559244e252c264912f0b2a0ee42b291608c57105420881408a2350bc31d85050ab6105420885630b250ca607c80fb010e1b4c288856106520f8e1e585948653021c16c811901ea0cf419c86d301f60ca41d4836f0a2215841b982b701d603e48fb883d0c762b342de83e30ba50ca607a82d907260ca22ebd4c10281173e3bd8a768b930ecc2d4c63b0b29144609e85ff0bc237da26ed22726a913069e7939f02810ca65c8813a841b1dec5474119841a056c08c420d85b203d417d833d06520cec19c813d01f61de41ca87ad0a2208345ae8b5f16c21abc37b836509ba23347fa875713ae19245a584c116b513765ae8b350b522cea106c4dd05b203d417d833d06520cec19c813d01f61de41ca87ad0a2217245ce8b8717421ae410688cd0bae2d1c2d4cf1b079e16a2106c6fb06ca3fd4106875716ca19242608b9a8b931bdc314871f0d721abc5c244dd85b203d417d833d06520cec19c813d01f61de41ca87ad0a22239447388d1117e13740f185c90bae109c1068b6309822bc42e745d781ea1de407d813d06760cf45ce8b37170d173e13c84270c522e645cf86490d1917265ae842716bd137646f8ff505b203d417d833d06520cec19c813d01f61de41ca87ad0a22172426e8b6116760d949318f1b0c922d6a2e4cb4717423c6c1b286fb0eae19245cd44dd91be3fd416c80f505f60cf4194833b067204f407d8779072a1eb428885c9169213741b29263098219245a145c991be3fd416c80f505f60cf4194833b067204f407d8779072a1eb42888f1b079e17245cc8b9f06ca192493145c991ca234435785a98db617745bf4511969e2ddc5bc8b7116ea18a437986b90e3e23944688427167e3c6c1e785cf0db513761068b3c879f022c09f4119879e03d41ce833906760b6409d813f023209bc26243cf85b204ec07a8395010e) (ReplayFast.packedGroup 6 0xdcc9bd8dfd12561e0c4994e7d8f261e644f74e19804e3da26b3c377076639f267ac2b31ef51ba628f84b086ef16fc2188bff1bfa16fc37483b9076a33d47a088f5166a0ddc6948fc90646359c4e64d2993fe17444fb4cf58b7e05dc1d98dfd0d0a19ac7128c0d0dd20ee41da8cf505660b742dc8d2913fd303621883b9076a303267ac17707511ba66fe85bf1c321ba46bd859902ee10c434285c719ea274c32d82dd290d1ba62df86e91e2e0b842e589749c3316fc2188bff0b82359e1c18dfd1c32359a78bc2e50dd1359e2df8f411ace27e270cc79d1bf9359e31a8d669a8b1bfc8104d3b81be356a5e4c77b1255265e5e4899699eb0ecc1da8e250b3638624d3c3b9076633d20bbc177134e0ed41dc85b5086234ec31b8d451bee17046d685c71f8627e26a2c43102ee269c69d863707720ed42da89f71bee36b42e88fc313fd34ee6fe8177134e359c1da83b90b6a0ecc2c986350d8a3d046a282871e2e34ec6d68f3b9d26093469a4d3b933a1e3c4cf49a782ee34ec4d38df69a8b10c431d82831e8134ee2188bfe8dd310c47ce86e9196b1b1431b49a788622d0c4d385990cb619642e585c70b8227e44be828106ee49824d3cb4302ee10c46fe83b9076a32d47e485b906460acc15b81df134e27e41bb83a51e8132d621886591a7649841bb8f46934f37f43c785df12f225fc1bbc431077200b483386ff1f6d05de5a183b302ee0ddc11a8cb486ef0ecc00f8f5d19690b9e1d98dd682ef05dc1d98dbe82ef0ecc1bb84311bfa37340bb863b0c6e161449783b304da16fc6e683b51b96086c6fe89a71a1a270c61b81fd0876007c01382e71a8a42dc3ca8918938700e41fb8ffb0fba42224d3c3b3076a372c0448f17186e3d041fb935f0be2269c4ed8315138505de21883b3077200b438990671ba205dc79d854301461f847a994329e770ecc75c4f118dfe3f1a738c5470a9239c2173cdfd003e00c478d935f0dd60ac417380ff05e20bbc7884145886210bc170814507493c5e01382831ed13c364ae878f12b526ae4d5878d13650dde00f91b306ed392e4c98783131d0dde1bb83b319a923d67c2878b0f3a28221bbcdfd085e0edc01683b51e1a23d417a8e4b1e2e408c15c8377096a116c29985569c9710c431b8f3b0f1e1df47258a089e7710c431b8a0b0f062814725c5f108b1253e3c58797141523d6786842f005a3cec78b8e4b0766061c47a894e9f0b27643c189d29eb31e2c4994f3b9e7611627a0cf4113aa1e3c4e94f418f3a1e5c5024f3b886218dc2f88f1e9e4f1e744f74f1f9bfa3c6e495878f125d3c466fe89bf0f1e1e5c4de89b705c22912725c3b302c2058c7254f0d9bfa10c41d983b70c7218ec7e386ff1d72264c3c587890f06261c4c48bfd131d3c0602d8f409de7064c8b44e89843e3a22778c4470d293b2e177814c9d7f1b4448d4e8fa91a45b40d690de9d13442c7954e4f885e4d442994dc99e4a216c8b24dad8b7e0ee41d98dad12f617542ef89f719ea27fa6d6c3b90766171c2e585c112fa33d44bc4d7b8b8e172c4be4d3b8862196c4ff82811a53177c4bd4cf58d8a164a670c1d70b79337649386491265335e00f8f5c92a7254c1908f9313a9334627c80f70931333e4bc85df13f1333600f8f5d067e02aa663c90d05fa24425a1c43104662d0a654c3b3076a06560ca9430994b00cc00f80270062247a651c3b9076e1cc2487c01f004e4d2a3e5c00f00163c8c792890e8dbf026c26890a885a7043c16987cb0dbd328615a8fea993b019c6944c9b849a4aba5becb7d16ef0bf418a8b7698e312642384c678886017c0c980b522e6402a62dc3fd27cd243e0c6890e98571a0c71c4b7f96fe05b40b881691951304e0ef8fa10cb12b4e2008ad2982338941228d38845339841148e38981f07a45e14a7994ba09cc53c4c0d856e16e45034c09968a0f32603c5b90b76159c3b6c76d0cb92d1e0828b4726bd2fde1a58bde97eb112c25e90ce97d33c9c7e54be7807611ec1ff928c97cb101486a4be39fc64d8a2ebc2e30bad2f8637f86c30f461d225efc4fd21d12f6e1c1827d20a92f36382874e979732840b58cc69793267c3c9899c96ff35ec5bf8ccc86cf38d41b38d4a89d70f1c36884eb176f119c24b4ba186e20dbc0614b9f86de0a141d44a5b850a296a5cec7b52785163e14a858f1e192e6e3cb827d07212e66a0890d0972f18d4840433786ee0cda392c3470e492e561998906972717449c04b9185aa0ce41d04b8f82564b9a347c64b2716533c3474b8b8992140a2f1c51b0bc52e260ab8cd4970f0b843754b8585aa0ce41d14b839fc631c20efc65903be19725bfc16b02e2328a44bc231100d191e8d885b9077200d2322c4bd0882151444b92a30c8e191405c889d913a145a5bcc60f0cb12dd624590568d2b08b4122857da606181c0028001042a3c7c991457b8af61a542be4b4d86122d325b9c04907952dc621a8aae8baf074c2eb44dd8e8a1372519c4cd24e6141226ed355146613725b2d23321592d8e9d28489091e4f340338407099a47fc3554b619ec64ec41e84b5d9d9246f25add21d1a5915b626584cd211e0f2424784331d92169c2b6802507d12d46438821b049d0a5e070829696970ad40d04b498e8a13725a3cc2b020110d6265843517ad2d168ef94fe96872cd431d4983858e260a59ec6cd092d)) (q (ReplayFast.packedGroup 6 0xe94186c34106860f5410841f1827e37f41d983b9076e07c41a1873107aa39c42ad83b312b2056c1ba41f19bfa05dc1d9814705ce10c409f83a303e2007c01383b5074a4b9415a81fb061a0a0c046865d0dfe1d243658419175d0c366fe8177076604fc00f830d15420cb41f1c9890f36263a186c3b307aa0c345c48948827f04fc8928f1e86ef0ecc00f821b065b3d7418642e78862099e1b794d0827f37f478d83e3074605dc6fe83b305c204fc0a382e704ce05dc1bb42679bfa19f413342e78862291414194d084cf0ecc00f8f5d19a6089c482421184ce0dda09fc13f05c207c437590750d3e46247c1821108b217ac66e82e6842310c432c85eb08b104fe09f83e303e2084419682e10862007c0189075020a11642f58a07074a33340c1432d82ee37f41d98e7f0766199474042119bfa0ecc738855b1949051e0a3867d0cca39da0a3ce750ce23a5a09fc13f074607c40bb8dfd0766007c0138139270a0ddc33e8dcc827f172417083e3074607c4217801f004e04fc27f817d074a4d8c9708373270a393c2ac413f85c2051c08a85db027d051e1f182e10aee0cfc0bc832d07c6054c1c1814708b6009c1d1801f03e24e14093838302ee0ecc29a8b9d0d8a08449c9899084230ecc1088f39075b18944c5421199b63a1c5e38c62828f049c0bb8dfd0ab60ecc73883ad076a27c44dd8967131218a47368e75087608440a381bf102221b22bbc3a31bfa0ecc1d2818706e603b4738855b13e21df44fa43e39bfa0f8c00f80310aee041c2e48f1a8aef0e8c1ea81f11bfa10bc1d9801f004e3c7c5c485c912ba14143ca895902724e142ad43e387aa05dc6fe842f0766007c01880ff1e3e2e244ae894d126e1e544ac85ff0a0a255c06f8d810e2a360a1eac01f01550e8e6fe83b3074e0e8c9a4834107aa0ea41708f0d199a2e221eac4310766009c1b7837306e21974062899d13421df44cf43a382ee37f421883b90766009c1da83a307520adc1b7837306e21974062899d0b7a26844cd86491c4a19fc74b43a3874e05dc6fe82e105be0b541d18ccd07a90e8e00f83430152238c1d143d591c626443c7898e87470ee41d9801f076e00c41a18731129203fc0af42679e7224120f8c1f107aa0d0c1d18ccd02ee37f41d982670cee336c0ab88fa84cf0ecc1338e9087ab20e478f43a3907207c46fe833f06823c34666825587662e220f8c1771bfa10c41dc83b3003e009c1da83d5074611640f88fc9269e0a1c7bb8f690cb63d741868985131e26342e38f3a83e337f40bb83b307aa007c01383b504aa3a447358e4d0cca3a4c60690991a6a07c4972844704860a0c0468f5d18c2181c1128cd90072236a12acdfd02ee0ecc1ea83b9076a19dc3358e97181a07c41d2825505c216e46bd892687ab05dc1d98e2683e310c41dc83b5181a196c0f883a487470e8c33b867d1ce50e8e74886831ce90e264bf89db1ee227ea1bbc3b31ba90c8e1918cce85530ecc0a0429981fe1272133ccd902ae089c4a4417782ee359a0f8c2b30b710656a0e819482ef07c421881770c6e16145c38f1f02ef05dc133838904f224120bbc1f126f605dc0f8834119ea099c0f1863506ee186c6fe8431077200b41da85fb055216f48fb836f290a2e1415f82df20ce0f8c14c89fd0f0627e214cc3b3076e1afc2bd88ab10d61f34467829901ae0e8c1ea849f8d9a127a1f1c9af0f0626ca1eac9e10f0627921d1c0df0dc224fa154c26703e20d041c4817708620ee401683b506e61bfc78a8b8507460b7c83390e904e6007c01881050766265449d8d3b133107c61ea891483db07c415481ec871305dc1c443d5876605dc70d827d04cd0e261d98e1a84cf1e441c486c304ce10c41dc83b3003e0edc01680311e7a44947ff82e512722cd483389710ef6125c4b98977020a0bf406f8d748713099c3c883891ace0ddc30d8dfd08620ee41da83d507c63c5431c85fb0bf20cd4392879d07660edc4fc89ff137a26bc3d0855d05820bf435f89ef0aee22ac3e6938f01ae19cc4f086cd09ee127a339c0d701be24fc045813887c737f433988f487ab19cc6fe88f50f22359c1db8f1084cf1e443398d671bfa10c41db897504ce3dec47a86ff1f8e18e2156c3d51ccd099e33989750f2237f41338b9f11e9099e339879112ea1c944d28635139a1afc1c483770c3637f41dc83b51e2a0df44e7826724be15743208577114622b42d082a9055a0f8c5cf89d287c714241d983b70f36272c28f89c71106271436683e28f2319cc6b38dfd0f2230447a047918ce637f44be8974871319cc6fe838912ea1e444bec79712fd1e466fe8673071225d43c886c30f1635144c0479192ea1e744be477b88620ee4016870520ce4c4a1c4c6731ace37f41c4877b166a30444cb477b87122cd43398d6702ee37f41d980271f0a30444ce80c50ef61e44502879f0f0e27c45ee8a0a8f2337f473e87930f022f74504477b9bfa27544e9877b0f2227645ee89ca871319cc6b381771bfa0ecc1c48f851822265c70c899c982310c42f98636933b304412682471a410e2633981771bfa0ecc4ce8915071236ba4cec3b31c2a24546fe879d04ea26745cfc2e51e7919ce6b389011e2e05dc6fe83b31b5e2e7c7c286731bad2e7e16e8b9e9f0b10c432d85e90c6d3c5e48082dd02ee3c5c59a83a29ef710c42f986389e2f) (q (ReplayFast.packedGroup 6 0x10720e5c13f0ef20ee41da82ab039607342f18909124e24cc789864124c5065621388d91f46235445f85df0d5e0b4409f8779089e116c22c83610d22154432086251246179c66e87ad06f224542c28910823f04fc3bc826d032a16fc0f6857b089e116c22c87b50f5217ac48a8933023e249a2bdc3b3076a106448b92cf0af507b62df8901003e009c03980910be217ac49189270d6e189492081ec832b0ecc00f8027076a065448083b3003e009c1da8459083a02347b586c51a5e248a2f1c3b9076a072c0e689091e2a249a2edc3b907661ab435b86af0b2a27e22e4c2d103de3ebc213458585920d641818b9a8af742bc62f411f8de60d7c08f45778bbe256a280c3f3248d020e1b9808289b7055c3e5431386262dda25fc03d17dd127e1db8a3e88ff177c56e445f84664d6a162c2c51f99108e2088aba86330c647dc43e389924a621eac04107850e8e2088b7287131eb42f1437788d62b7a1a4c373291104fe389813e8663108c25f4307880230ba16cc44728d10a5e791904c8527058460d40e38076038a0fbc155206507c60b8943c828f0ee41da8292828b24bc09fcdfd027e3c6a0a1c2c101b904fe14b814302ee0b840f880dd07720ed409f8145074a0adc1b9836d05ce408489289b3138216f435686c50612051c7bb8300827f05dc17081f101ba10c417d82d907da04fc7bb85eb0be2449437586370d5a0c040fb94fd199a32ea180c981140627f44d986250586163a16cc297028605dc0f880dd05b22ff40a342d982ee0a5c17081f701ba050c5a1830d0583248c48b83bd12350a5e6fe8033003e009c0188296855b21fc419429983e224ca14bc795123d05de0bb891484ab073c48441f183e224bc5e48dfc810710c4217836d010508463c1877d140907c606e8dfd03e208440a18297053220e45fe89fb077a09544ed42998efa37f212ac5eb04a90a5e3be89e284ab1d4c21886591bfa1df450086491bf508463be878913e107c60bb8dfd0efa27520bbc57b125d050e1d9801f076e00c42e486c720ea050c16d8298828f27744fe83bd13c9050e1d983b709f20e8a09fc90f152103863618d4481bb050c0a381f0815316fc06e80e1027e02a20a3c15307a902a636781f102a6007c0a180a9068e0a9a0a1c25503e104fe0bb81f102a604fc6fe83b3003e051c3a68347028602a49c98787130d051e48a86cf1a8a00c40a9801f0f0e0ab427b810105b20a840a1c6cf1a8a0ecc00f834701524e4c4c940e183e2054c09f8dfd003e00c407081070d9a050c27b81471a8a0ab20a3c9cb0f0a35144ec414383e2054c00f8031020e1b341d983b7092d03860f8813f02ee0ecc1db8143134a0b1c35a80e10e9a0bec93488cf105a0a5c24f89c481c337f409f81f102a60ecc0a389d90f0a272c27b89c501c2328c6ba830712a626da0a3c6ff07720ecc1db873120421b344e280e11aea0c1c17a89b6828737f41d983b70f0e051c0a1834903e1050e0f881531bfa10bc1d985011946050c1c58d748287084407982f50582050c4d180e113710b064af80e112c908464f280e1136503760f88153027e37f41dc83b3003e0edc01889d304220ddc27b89e101ba26bc083831301c20f8a06ecdfd03e204fc4e9821109ee27840bb83b907660edc19889bd06020b041c4893f01ba0f8e3988d7487131b3c16c82a48583054c00f803105820402198c6cf0e0a0cc43a442c185b21b3c0a982a10766007c160437787660edc59e81770e9a07c40a983b3003e0ddc160c34701520b021bbc153003e00c408383498766054c00f80ab02bd08460a9842f0766007c01882ad13de1bfc81086cd0d9e140408389e1135e136c0708d8083e3084447d81f106924d7c0be8122869307c41f1821111f605dc6fe892b0f2624bc6fe84fb06921b3c7d982ac85834e4c4c741f1827e37f40f88f4103e20f8c10888fb1bfa13ec3d08f26855b0ab44fa878713dd0ab63cf878d141107c60f888fb042213ec1f181771bfa1b0c1dc83b3076e1cc48108be10e0a26ac6df82fd13761e344e041f183e215bc1f1821111f605dc6fe83b30b0a26c42ed82ad071237541d983b51b9615bc1dc8027129e17f43d086270cfa3c544f889911b9a3da427c83770a9a34340938dd300be45d2156c6bf07c60b0410884d511f637f41dc83b70ce613e44f1894f0aee27a422f847f11021f347858991055a4f0c7cc8941137e0bf47e646739bfa1e844f845db8bb63ddc4bf45db87c60b040bb8dfd076637542ed8df70bd6280413e86650fb1176e33b8dfc8b0b0f8c2bdc7971bf907c61f1821111f605dc6fe857b07720ecc27d81f1294227ac3cf89f883e30ee41db830d13d61e340f889fc8af7248c0bb830d125637f41f18793125d0f8e09f891484230f8c1084577876e0ed437443e39bfa05dc1d98e7f0e2a3742108c8fb125e05dc3a6834b076608440bb874d0696335a196c6d30b290ab61d9801f00621b1c4f182ad065a2502156c2e507660edc1da86ef25c63ddc2f689e913b60ab450043a38d8e125a1bbc9410766007c01889e3065b2d1c69d430d87720ecc362859483e31cc45f041478d9a127209fc177027e051c0f8830d065a116c55083d502ee0902196c1770e9a0ddc6fe8e4b07c60dcc2a6925e861b04fc0bb83b3061907c69bd813e828f04fc0bb8dfd0766051c17381f105c2) (ReplayFast.packedGroup 6 0x7be28788fe839f007c2188637023e3d741b082d2828b022c08f8431039e18ec18681ef06c2116c6dd81f50f6a05120e7c92f086207bc22c82c30c6e116c29a808b023e0ee41db83b5027e1ea43da81f51c2e0b5c35586ad0dc62a44039802d0b6a0c040e7897912f61704164c6251c89073e16489cf134a16440e742c98de604fc3bc82c906be2e6c42388491fea2254931871f0c9218944fb402d8862007c016802700620ed40ef86470cb10b5e08f8431085e007c1998710858717c44d341f5920209f448a41ef81160ecc00f8027076a15ec04884170be224bc2f58901121a248c0e5892705861aec2c741cf839e1aec161813f13ee27ac0e687a90f6a07bc18089cd102e0d7c4258b9a839f18946dd40f988b215ea045c1cf01f2296c0e9811f05ba080c1b7801f004e022c2fa81f5011d022e49781cb0115073e045892f05ae073c0e542d785ae0ad407c892f027e1ee41be87c103a6047c0138261017e148c0d042d781f2074c08f820305ae0802196c62912090b5e497813f01f21ee41be81d3023e0984497808b01f2007c013929b0bea072a15fc3b907660cb2045c0f9125e04fc1b28431011618dc0e787b906fa1f040e9811f004e1a7481b875d0a460edc5a58fc70405022e1da83b901f224bc09f836501160b943dc8f1505ae0afa045c01f0b0a03e40e9811f0402080c1c88365003e009c11e80ab02fe05e404585f7011e3efc15c81f4811724bc09f808b01f2074c08f80270f721f041be82610d3a462c2aa4333866602ac11e4391823e08ec00f8f5d05a70b4c482436581f2074c08f82dd040616fc52d836f125e04fc3bc8431003e009c1b286370c7630442fa892b011e16a4486839105f60cac54d86f712210e461b7801f004e023c2f1823886cb0b741b78365199a0e821b2c23d07590b4e5e08cbe857f2454495890d124e171c5b641f583a6009c2eb869c811711641d983b5011610742fb892b01f2074c08f808b04020afc4978459027e0ecc1da841d0bee10c42fa86370bb60e443dc837d0b7e421422d8551089e1de436e88d5117e07d47ba87770c82072c34541f581f2074c08f808b04020b5c4978459027e0ecc1da841d0bee17d41c887b906fa0ee41db86d70d561d74131408b87220ed41db845b125e04fc2a884b101f2074c22c8365210a113c3bc811f076601cc20a808b04060ac415f82e505ae1ee433984d90c564fe4215861b0eee190449582d303ea1a2a169c5c713ce26b44ef82d31279136607c81d3023e116420a820305ca0d9449784310c6e0efc0e58ee0877f34a42e085c713f10e4622d892f027e03e40e9845906ca047c218836f0f5a1964131436587720ed435b421184220d941adc6fb024b527c8e140f98862049432e8379023e24bc4998909124e04fc3be89d711e222c4468938b1246073c3dc892b0b8e470c48686d301f2020c5c841cf8be6269a092c12506e605dc3b381cf0f5224bc1ad8914839f04941dc83b706e605dc3b086ab0eca24bc3488908824b047c497813f024a1eb43d581ce848f091c1268d22839f04fc3bc80271ed210bc1d98033003e00c4484891f12561abc2ca83790722249c284875f0c96073c2e386db119a233c46b88ad112a227c9c585a10b46248c34c84d908a2245c2fa8d571d2631ac29683bf0e39136609f877907720edc2a586ab09b23afa2cac6af027e1de421883b9076a190432d81d70b7216fc2f785e90db6245c49188d508a2189445f868a87231abc09f877907720ecc3bb869f06f2249c32585c70db6233446a88ad117e4e2c49193f90b2a17d430d891708a21a2a1bcc3b9076a3382092c92f027e047c2188033003e009c0188915121209d4092835b028e1ea432d892708b6247c3258e2d0a7e390a1adc90904ea0d6c09f877908620ee41da892b0d5e0b341bc865b03ae16e42df85ef0bd21b7460585c886f30b34357813f0ef20de44888303109a0e44491884b1e1e234449385c70db904961d98915027e0ee400f83b7004e14243b1875f20221aac34887a90a46147c49588ff123a04942bd82cd034e0444047891711f633442ee888312351a4648a8275027e047c2178033003e009c01887c1123e051c363892709fe246c32584d91c7d049680883b3004e00c41da841708321a4483c808b0a46147c09246b78bde16e2348c3b3076a116c3e085f7082d0b4e06f82d2858f0b1c96e92f289730edc1da812109711a3e039841c8ce71aec35789ae8bc7333480f45859eba0eb6471890486c30d841d6899086c318a431389fa823f047c497836103fa16142bd45c98b7e04fc3bc83b9076a248c2fc86250b7a190434645858b7e04fc3bc826d089e11642fa85f70bde248c49589270c4a1a3c3488909117a0a144688915059a2bd21b0c3b3076a0d84a788ca886c30ed41dc811f1f92249c497813f0ef210c41db858506c2421422d84590aa212c448e85c9124618dc3128ee08b93022c47b807307720ecc7c680eb085624ac35686d312360b4c06f890c8b0b171c2e0892b134e248a1b0c089023e0ed41dc8fc9125e10c41d9801f06c20a044828f5d0c7618a47488cf71c02025a1b0c92708620ecc00f83b51212196c3258e931d9a3adc04b8cf92366050477f81cb8c4a248a08fc26d120224bc08f819592560ecc1da84270bbe23347fa81cb0b9201cc2bd8459032a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7d40a3837902ee24cc486864106b20d6a018c01f01021e9408886cf07720edc3558705027e1bc43bc83b5006223347fa89330c9e1d5c1c089088063020436783b9076e1aac3948111059a1de41d986dd0d663dd448d4027803e02043d28026805b007c04087a50b7e009e0168926803f020c48a8033003e009c018891f0152020407c879f01e502a66fe808101521ca439a9020815302a408f80330062007c013891f1eba02ac040845b028624344e48725011a15ea0a1c083122a1e846fe8081003e3d74055834b031206bc36181428313020400f8f5d01560d2c0bb82fd031239520a1c083122a02041dc83b71c2e1aac17e87051221047e04189150102007c0548f5d01560d2c13691b3023e4d7c3a68be10d8624343bc8933179a1d3c22d835f12221bc40ca40a9810602041dc83b7015209b448a811f0d86050c6fe87a308b624cc1af86ab166e1cac37887051222065448682db054106d615f8922823f00cc018801f004e247c041891504da0204495879f1bfa06bc48686cf023d06be041891512561e7c04092f311b23e8c0d788a511fe244419b81b511f5065617e88a51caa39744238667103506263408b371cb905de0408911066a09d4484413f86be0d644e040a9815204fc0a1c0f9124104fe04083b9076e37f439580a901020ee41db813f0e0a1aaa09fc13f0222050c0a3c27b1209050e70b890505fe244209fcdfd01022cdc11f411f9a8a1efa054c0810d8602a449589211bfa020c3cf8914815302a408f80810d9e243208fc0810e6e0624361892b01ae1de435682c68223020c48a40dd8d62170c36e40a9815200cc018801f004e247c06e80f91bfa02041dc83b70e5503e6041891501021e346a2893281bb020c48a80810e6e1e846fe40a9a0da23ea041c0810106246c36680a911f6037400f80ab07720ecc1db80f90d561cc47ba40f987720edc07c83a681bb007c05480ab010602041dc83b701ba0e7448d88fb0d9a03e6355872920d9037604080f90d9a351406e41078f4e2dea07cc083123502a6040808307660edc48d86cd09fa125a016c3b9076a00b42da408381020ee4019801f076e009c01880831bfa03e437f80a9123e1e6c35580f38d8624aa054c08101f203cc47f9277123a04441b9808324be142437f80a903c60ee41db86ab0d961b0c19181d5125503e604180dd9bfa0204499878326f624aa041c0a9010200cc00f802700621e9c3d987b11266247c49585df05a21acc041836915aa2424488836f065d020e04181ee815311cc04083b9076600cc00f802700622404054834906f224cc4938cdd01ba1de43d987b108b6247c49586b30b8e1b6c46688ad1fea03e449186cb020e17d459b858c820f02040198031003e009c3d9891f0692337448b84511d8903e61bc892701020d2449980270ca249bc48482ab050a0dbc134875b010602fa06ec0811bfa03743c1892b1f8617dc2f982c081532404239808108620ecc019801f004e00c407c802d0cb2051c2f485ef08b20b0448b80a90f66247c2288e6e81f30b9c07c82dd01021e9c1d440f9810210c41dc83b5050a197432d87a71f9217a42f7814281d738a4719859b1c6d022e5568d128107142428584b91239020604180f926c20204083808b125e07b42bd4083820e0aa2040c0f90102186c15f81ca8103020c22c83ed010205dc842810701f2047c21883b3003e03ac1a280ab1c6a18dc2b78e2f1c363e3c66240eb876a047c083808102ee116c2a8845901f210c41dc83b3004e38d431b813f0ade1b4c15a82b101d6068405f8e1b1896351c69291f31c51020e040817708b2041c07c811f086218ec04187b916ae0d8471a4083810205dc22d810701161ea40ca4081886203e404083390c760cec6668107023e24bc19688fb02ae3322040c0f905aa022c08f83b9076a0e8415c82b701060b9c04086d30d9216f42fd81ce827f10c48f88636820f022c48080f9011607d408f82a304f20dbc5c8890481f30b0c497813f0ef203e4339808b03ea041c2df8901125624349c38279119e241444a82991306035c1088ccd067e0cac47d8911045e135446542118116240407c892b058624bc48681070b7e04fc3bc829904f224140fa811f05a6244437b8a9b0cd21a041088e5512661eb422d42d3827e1de417a893304761bcc30d8a9a85330b0c045890104f224140fa82a306de2434497811f0862009c17d82990612244417a8b95017e1a740ef8264858703e4154c08b032b24040ca892e828b01048c9410781f2022c08383231bed041e07c808b023e10c421783b9003e0edc0138031076a0b4c0fa892f027e051416b808d1b5a16e42da82b703be1d742f1901f0f5a1aac15485030da20b0c083822e85af0b4c16b808b03ea007c0138145011a0b7c08f82a907420dbc15142a9867e0aa216bc77901f224ac486829927010b4e08f8e3305a603e449542d38116177c48042c38aee2512154c4310c760aa214cc92f121a0c8447d41cf8116007c013808d028b2a4422c8ca881f3051436283b907660edc35593f9028a022c0e785f101f1073e362801f004e024404685f11ed505160a284310c6e047c0e58dba828b022c00f84310c6e051417d811f03ea0b8447682990f6a073c11f80ab28ce10c431b82c30397072c49742c3885e14bc0138033003e00c47048933123e) (ReplayFast.packedGroup 6 0x19d461e8595a52e36d22c8c44f1a2637ec33a80d51b69163e04c835a8b0b37f42a4811087af152429f8efc8223016c1fb843b007a04b4088920f10e221bc095885310b64c441e183d70d7a21f2287cdd701aa34320ffc1ff0a1d15ee16a829e8a1f37e46f9850f0b0a15ea2c6c6d9172d161602f861e8af7113c04545779a6e0224711454b955a346a19bcf51031a0cda296c43b076212f48fa94e48a1f37cc2878c3c8a571c6c803450f9bf22bc4438843b0762181c90144978a5e4fcc29543d9a5da23cc8584255870e51ba0d6cc2701aa324a07ad1f3035a03d20ffc1ff1be6095494b8ce707b2453494b8cd487b3022494b83ef251221bc1ec860f100a32621ecc089252e4a244378f2507b2330212ac1ff1be6095465d43d9a382325a12ac2551bee0a8c22782c108320f642a58c5e87b310ec1f7928907b2143a12acdf7046a10ec2bb8255009a161c9e783d1104a18fc0a9847307da125a12ac2550a5a317a12ac235015a09522bbc43b089e0eec1f79289083221bc792857707b231ec61143d990e60b2c02d803d22560f622bbc3bb04a9152e151852d87ee0c9c686450f864e307a12ac2350a8a113c06a91b3015e00dc025815304aa31942438d8484ab151421d83b119724a24618887110de21cc429825510c50f66438886f10a6216c1e1908707b111b61af84b8854708d484541ff83fe37cc65d82a31b9e45346fb42a39bee0a8c1f683f722b2317a151c43b242221c444785451b9e01342c383d108e6510a0ffc2a31be632ec65c81ff05a74e7c6b041ff9bee0b4c0ff928910de183c1f788051a250b4e944887110a6223c30783ef0a1e12ec2a28dc308da05c4169450f8132183c19c446d807a30f2151cdf7054611b46488cba88db11b4944886f0876142c70b90a31c6d142e33a8dfa854737cc9448c3d10e60b2c1f783bb00b600f489582a289c70e1c83144d9a2e607c225ccf4b0671125e3898aa2890f04ac907447f9526299a236ce050cea36da21ccc3f1ac604ac25f4435846618fa218c7450c6d10be119872f24c110ae1af84d2803f007c36f441f803e446a1dfc01f14650ee600f8b5c876f007c9de43b5803e436a06cc01f01b1047600f811c8227007c08943b3803e2eea1d6c01f155d0e8600f846c8723007c8994381803e3e6a1bcc01f17ad0da600f913086cb007c83e4361803e20ea1afc01f24e50d6e00f925c86b3007c93a4349803e3d2219cc01f087103a600f80e8806b007c01a433791ba1fa2127c43b049e086c3e289311a7a11cc29a92a4849f093c438812d0a6a340a19ac2390c7109d600f8aaf086a09d2199c0c300d20dfc0d04331a0da41da197cfed2219003e122800e82a3123c2c492ec801f0bbc263819722961fa4400881d001e0542196c47b09c5084e30782d8801f003c109432ba1ae42ca191cb4525d90c3600f8aaf03ea132c26691ad23dd0c0600f91d500c2011480080c101323e6c0d082b5022e07d455c41ff803e405c8ea80452002030404c9157030a36240ff918b0ad6178217fc70f05ed0b9e009929c85b707ec30541f5803e183c55780991f3607d421a85a50c6e44047a78b7885af059414b8851111a0b4e1e184e505a315bc87b40b580b61324804854f016a4382166c01f2132005c0558069252a096c7f0809909921b7c0cd903b09e63c1c976828f0b1248f43a440b58316128c05a8fd525010b1e1188bce8587315c2d281f4858308d491142bf883e4f82155c05b1e4a216c62e938d278d0aa62e093c6854700f41fb8073089e21c4437885310b60f0c9e38419210d0a66264923884eb08e492142699f9e05eca6c425590b60b2c198421183ca252a0fac01f0c1e026c5b8911683af075c2f48fa083df14d439c853f1bea121c3688dcf0b06161c244926b0d560e7c3af86ed0f6d07b639c8d030436509c69e8433128d07868698d2683b738bc0768ce283ab18448978596839f1b4482841cb89863fba0dad02f0b4e30520d7c05f088e45ec001916a832b007c0ed81e10069062600f905f293a1dca0bbd3cb17320e8a0a3c40307ce4a2c1f2414380721f548f5413f807220c2092c16f1de5047e0c98644822310ec096920b07b103e602f932e81e74ee4070cabd10dd03763af8fc6815325a46ce4083856a4102040cc79006704ac6ce403182b235e2016c4c3219d009e6228e030ff235a200fc01f1bfa020c0408915004e1e74070892a804f007c6fe80831eb2245200fc01f01020ee41db87790f4a04440138599005a0b3401886cf126633741af8b370d561bc43ab88f111a203740da4031803e02043d28933005a009c2cc8111003e02043d2877906be00c40a381770df6243466e85c7024900c601680270ef200c4486803311e223442e391c2806704441af802d059a009c2cc801f01021e943bc8cdd1222171c3ab91c312de1a644668311115a24142d0833504a900c6088835f005a009c2cc801f01021ebc3bc890d059a0ee41d982fd12de16fc9f683be805b007c04087af1255009e00f80810f5e24ac0168027124e00c40198111003e02043d2877912662434480835f238648ec46a8311198e2064482833508fe2422019c0310066044400f80810f4a1de421883b9076e0de42f4865d0e5602a44868923120a0c445c940a98222020419a8281198e385a019c111003e02043d287790106)) (q (ReplayFast.packedGroup 6 0x8d494b801501320a8c1c08f470ade0544154859682a33084a238c24825b05540648f51234e0cbc3f5885f04de1a0c096848718c904b61c091131915044e0758235015a03ac155801500b2113c089812d02a203546b541518cda341a096c235252e026415183811e8e33fc60e8d050ade0542089c44f055616fc075929707a6106c11a801500b202647a887eb0596217c1378683022636145698c30822702c41c0860f24c2444ca0d819f1f262e946d440eb8b0a38d40bc804d055616fc2c2801501324aec70b8159087215dc0758d25060219b408940eb81920f4c7a8832f0fd6217c94f812d01d515de21c858502f2005415583d30aee34242c88c3321ce36f22c8c44f061915de2c291a7186505e6227817928d5121e0218f510fd21fac429885f28bd05e62438585002a0aac04c81790aee19b46de457786023422243c2ab0b0a01646ac84871c460aa4626448780b216146ac8015013230cc15490e70b360e0471244398b0a10e2098c21d029900566f980590b6a1f5c00a403780b2367200ac0150b6a04c41368327098610ec908887100b20ec42c8848723b615da00ac5b5046a02b42da81310556113c94b83d30b7e106c11a91b3150200dc2f980c9098610ec1d88c3700b6169400a90388be701646ad45b58b0a36d2243c03b0a8a121a2d2c05b10060b2c42f8ad08b23476c6c1443980b235c2098c09d07a6022c02c85a5087204c46b186790cda0aa42c89297011235422c8c6790b223452154c05b191a04ac3e8909510b60aa22c8cc810546320a098c09d07a6022c336813084ab01142c841318b4a02741e9808b0b7e016412a86870d0638fc71c9245030a455c09844398b4a02741e9808b082e01647a887eb0cf20b2c70192970871169604e83d30116016421d844f242232e47808c29064e011467e8aad0b234f14288c185015511e64568bb10d350cbe02f832e886343fc87a885080b33de402c42cd82b206347a882ef052f178c3f4414d831a0bbc0ac814c82f3017c90b866d1b720e046de412d870238c202cc09d07a6016407ac3f50115016602c847901ea0aac096804b236610c2096c12d02f20b34056821b1b8610ec908829710dd0b3664386791a3505e61188179279d04b6643812c81eb37cc15580f50d0e19e46dd40f5855611e402c82cd08764e7c23f8511242221bc07a85858d0e0aaa288d39f013210ec22783d3211a484443888010d0e385c3368dbd168a51d46dc447f8d0e36ba23cc2ab0cf211e41938e0288f3012c8d982ab064e105a096c6791ba9016602c812d055610c633c8e0280b302741e9805901164a5c09684178d0e36da096c059059a04b4193844f155a0eec1e9814117a2105c56542ab859a37da096c059013a0f4c045843b242221bc193812c81eb03d470b412da73e1a1c54b80f5a52e3424403821b052d016604e83d3011619e423c8431013a0f4c0458059059a10ec6408f010cda1a0c9d1812d1dea3bdc77785350ec603d46a8825b0182070491e866120a503d621d8f01025a00f402d80f505561f4485c4479813a0f4c04580590cf202741e9808b087648447808c4488630164a2642558d0e19e471e4059859a012c02c91b302630f4c22783bb083610c202cc04b236602741e9808b08764844438887710222104400888f1e0215147bf8153273e035c61a8c33070e130c12a944300b211e410e82ef026110c6102847e877f09d4236874b066f16948ec432589a20ce2166c09d07a616fc04541ff80b600ec09581ff19190b0e6318d8318aa3a3213ac4d10c2e0ce2098c131064907fe3f9916c82d3144430e4151807a4f7205ac60f05860eb413a84610861022e65d81ff0b0a022c05a81511b9e017c6fa94e5242e1fa41f688011f9e46e46b0415182d202d40458df71b9e186c0a885e10a1905466fa807302a231546b04169811605a2134c09904d105a66fb8dcf02d237e20a8c151009a02640bd849121363dcc1df8581211e3b2489141698c1e161c69692ed09fa42fa05ac08b059a16d46fb8dcf009a17cc2c88f79058e370c05a8c29044a05a419b40b588760fdc05a94dc8be702641c0850c859b022c1664591882640fa166cdf70b220b342f0d12d1a250b366e78f7901320e046898d61059a00ec0958535241d164604c83810a1a373a2bbc57718c5022e04585910bc1178e400881d029917861f7805f242e37d22c8c08b0c8216d47bc8d610b2230f402291571eba054c0bf821b066e370a2dac099070237e2045c08b0b691776264809906b6185c0bd8b75247d022e30d844f1ef2022c1f783bb089e106409c8d61143604ac61e45db8c1e44022dacdf71bf207d4689459b9ade315470f459798aa34ca2c2d4ab0b091646021805f07de456c09587d30fa24254924885311662efa2c2cdf903fe16442c285970b36373c6fb914d1879166e1fb859b046a48dc2da92290652366a2dac05f1afe456c6e487d08b370fdc6fb85b50b0e02b485f92ed0b3613f469645978b2e37dc6eb914d188d165e7bc8dd7065235aa2c2c1ff0b0a165c6fd45c98a923baa2c2c5911bf619d46da823509aa161408892930ade03d22dac05f1b5e3d347bc87eb2402356a089cd4d1cbe38dc0898edd0b5314fc81845a189c638e41c58e168b3718c4a694113808a02648e98f7900c2405c131903705660764089808c8b2f) (ReplayFast.packedGroup 6 0x45dc6a389428cc3344c330861f1be649b465d91b707f637da330c661039e373a339d1a507d5198630f86611b9e0124203906d030e23e460446618c3e19846e741cf8c3e49b403393a5279a101c2c183e700e2073c21790e31e6a429a330c067274a101c1f38f9121c515262a4853f1d6919462a3818d251d193e6d8821d1b81192e3e38f230299191e65b82231b8111be23784d308d62cca322c8e70c85052e0a58df68c871a1c615462986ee0faa312c2390c7d080e0388f91296a080c15a84b28c43143c74d461f8a1e376a2f9c60f225e2d142f941458bb6444c2b7821b028910a610e8165085252b441f461d8c1e44f419c460ba7f20cd43b98c128be7133c1e892f70c6d0ece1d982028bc31504a1d456b888e017c2b545b5809e14ca197c18111f1000e1978f3100061c2a2d2c2751f8e3d1a20dc41b1769166e1d38a4c8b2f08dc9aa459195c608e22c4cfdf28e91616856835f246112e613a84b88b030e3c2a381bc8aef161c97684670b0e34b497b92ec8ad70634195454b802e4262299d23107a114b625e853b0a2d143e00a8de48a03081452e44c5a7f2121a253c53b18cd11be269856b08de00d2243c82f09a61a8c2c944798ed21d742ab446381a2134a21dc82f067110e6a0c865a8827343467e87f7183d0fde1028a6487eb14ec81840a9815239fa1f7d2051c2d0f7653785d114e50d9e1b38c3a872f338c66a847b194d0d9e8be8db2866b0adc7d08a06864b19e459c43018c1e444ca0a83ac85db155451b42cf832a16f2114d3991ed1084e249918c83d751d466541ad8c260c92075c46b096100560758015035a481c0b181ad002a1a1c8a0866d045236d46f98dfb0c1e506c53641ad842608a4167860f03d606b400a83f51bea4ee4402886e842708a416781eb002a0fd410942cf802a0b0e3368dfa8557086c43141ad83d606b411480150cda0fd46fd8df50427084c154c6831bf908a600a86791bf106b600a81eb0cda06b41fa8df31bf619e46fc860f2836370c11182290fba4012114c43b0fd221744388bc483d717840d6c01502971a1c6da412d877607bc2ed4111a85e487c31d410f8ade0f52045c14b1041005600a808b1975035626683388117022c136843b089e043c1f78ab1012e04b402d81ad0ff63cac8d480d50a020444429854903664c3c1ea868d196622f43e8884510b63c6498441ad87de10ec3ed87df10b60b2c42a9309294e4f2498783d5039a0b3c2ae86bd102904b6045810f07de44b404b410f811609b46fb8dcf025a41ec8aa8229021e3fec10d82ab1ac248946fc410f8072016c1fb843b0fb61f7c3ee885b059621c4984928100f23fc49d18453021e04bc0e6854903d6494440981ad1762118c2534229825a022c01c805b07ee09b421d94d50fb61f7c114885b05961424984928100f23fc4333810f025e07340f58479102508a61fb87dd10e24e8c6fa412d811637dc6e782a904520b0c2f08c3d1be604b41139346825b017c21d87db1e4a216c79688210cfa199c121818b1bfa04b46fd42c3858637d411494e50fd21f746f9852d0c424d1a161c229057e0b0c3038227275a0b363ed93468587345c0448c40857f0bb468a4229855210ec1e985e100be0afc61e904b1ac200fc0b39169031608a4a6e42bf9bea178402f921717d20fb47e78d608557358c701858716ca43920e2c1c51bf50aa661e914d1bf1093e0448d128453104c69380490796122484785810b1207f42a787290ebe49ac298839f072e3f74956421185de370a0d6c3b10359022e6da8015197608a4045821f187a3cac3ef82cb0fb6216c1f787c511921af43408211294d08a604580150452093c48984c484df381c34b8dc4849f022c114843b07de24c42a28df2845319d404583ef002a37dc137824f0e8a1ce43448e13045202d46428d1e84df1a042278e890a9507fe30783348117022c6da41ad8f92216c32141798e4e1ee2089d3150c6d03d63ee881d0eb1022e2858db501d6022c6e780151bee03d405a947081eb03d48a6947081eb10ec61e8df307ee48ba045cd131bee044c0458dcf229a37e407a8db48117044c00a8cd5002a453467480150115044e075811302f2386c6198dbb1386086c91141799866089c4e1411381d6044c07a8dcf0d1237e46fe860f154904b63b188a90cbe04b42cc83dd0a65044e0898db482a3183c81241139bee05440898dcf229a03d46fc4151802a331408980150d02339c00a8cd5229a33a2096c4cf211e4c32089cc3d01d60fdca25907b022638f470e8e3b2446086ca1f411387ee017c7018dd11bee488c10d91211ff609cc88340f588761a52075c0151975022e3408cb080b313dc6964015813a0f4c07a8014806f04ac01d8d18802b005404e83d30cf2022a00ac585002a03ac089803700e601141638f5d1cba086c1668366806f00dc08980eb055616fc00a844f07a604b402c81ad18aa0aa48738efb1d2e163c75091ee80b300541558113006e16fc02c843b089e0f4c622805b191a07fc15487d108e6216c940868309460afc74c8299058504b60aa80c91ea2469c19787eb1912217c13792d70d06324c2518299192900de01b811381d643e408980eb046a4a5c15580150132113c096815102f2035462382a90a1d05e604c9297046a04b40bc82a921ce34e20bcc099252e08d40968c2282a3))) (q (q (ReplayFast.packedGroup 6 0x377c38984bd0a6e4ee4438888f246a454a0ffc6871b61052e015814b0946080c0ff802b0296128c6fb84350c8507fe6fb802b0296128c321802b013245dc26782750c1e1d8c1548659009a46b42d883d90be5052e015809922ee052c2d5842f16f2080c11a8f4724c207fca62420387be02648bb806d07a9052e101802b015a00ac11a814a840700ac2c28df7082e137c01585851bee11fc197820288ff11fc6fb4585813245dc11a84c51e8d104e822841288db183c04c8339046e49843a0846d0b6240f495f45778c1e026419c84cf0b4915d62ba802a81f7183c04c8339099e03ec7a34575809a4f12237c12b00aa46ba217c60f0b5650521f0c09922ee491411b860f085e3d1c93094150e8216ac2d885930d560134233846f07c24f82251c60f01320ce413a8235094514966a0947f1cd114661778a6283930eb404c860f0aee161c0e443df813245dc30783df2251137e015809922ee01b41ea81cf08424ba41bb88e08947187418344358c1e02648bb84cf04ea05443b1865903be16c413086ab06de1ccc65a87b887bf16ac1ea81dd08710f562d58b7907d61c2429243078c723edca1742a9805602648bb81cf0c1e1d8c5bc85b109721ccc31b86c50f6e146439041ff8bea1e9c148402b805637920e4c5850c6d0516389856f086900ae2878ddb005632ea096c03d060d00ae15481cf0c1e00ac2df9425016a16ac5bc8a0706c2008474e83ed028a04b461b80970b2104b630d82a9005605142d58b790c1e281c1b080211d3a0fb405a9425225216fc26a850f0c8200e40968261124a07242d188af112a08e417d874515c624b43448dae828b16ac5bc860f140e0d8401083eb22263d1c930872d0c96497a096d129048650942df88e70d0215d46df402b839e30f4154802b025a05140ff4301a2fa36d20ffcdf70d0e34240ff821b2226190a0ffcdf7080250fa0a2cdf7075a132c2668145235a11fa0a2c60f0c3d04b6154802b0c1e04b46fb840115c61a343438d0902c21a44576915c825b37dc200809b0702183c57181ff0ade0f5442c87e51e56086c31d83010b62419a015c1cf0c1e239c0a2812d0436444c9308f470e7e1cb475c802b0b0646b42518ec9091200a400c84df08e20f7c503935c825b073c0c88df708023fec3ed87dd1e4a21c42d9802b0d324b54341812d1bf91a660658d168b6705140e781911a1a3f4496982430b66374a0a2c19111ce37dc200860f0776051410d92611e8e1cfc2b7859307aa45742b088510cb63c941218fd102c2342a0a2c19111ce37dc20086911a1605840a24695832605b42f044a38c1e45dc88b858b1d9100ae473860f0702132401585b3005200842c5858326ae128a344c6890e45128e251872d28d90d86307833906c211842ed461f8c6e1d140ff45b380560e0401080290992183c8fb865b0ed216c4251873f0b161b4421084ff0a3e0f9a015c38100560084014860f0c6e1cfc39694570947132435584ab07ce11c424484208553073c61e8df31976143c6ed85b30552187c0a542a98b66064415484a31bee10049dc869510e1128e25e8537087a44a4a1285ab048634345bc84a31fa10aa62d9861f1bee37d41548151048606446898fd10fd21a563ee922c8c3f50946e745b38b66187a346c6871c2d187e1fe80390c3e10f429b868d1231187e0a585ab16f237d43b1861e8d1b087c6da461f9b6a1a246fe45b387fa1a342df860f0072073c0c88d1300aa0c1c7e882430cb616cc30f869180aa0ff476385d522411a366fb8681a7e2025a330c7ad20a9192e2558fc68c3f086c8b8451382c6130c7fb44a38ea61fb4792889910de144c9dc84a307da4352092c0550249073e6f2861f039e192c93686871bed192e0448db48a4f289405f41cf839e37921fdc15b031a112c29d840728a1080e1fd8d091a2e342c21e853f0405073e0e78d128407063c10141cf8c3e49b40e78df6880f203440588011e4a4aaa101c8752889073e20381cf01320e0402292bb04064a5c3438e171b720fec9d1886f02b23cc2203c203039e187c93680670c96101c768860f01322c842a2818d064e0fb41f385190a4e294a203d26d0776183c04c8b210976011494b8067098a06342038b6f0d02398c77686611c75101e04c84068d03151494b8b6f0d0239647208387048a4ca2340c5451e62223487b84e48c97080c1978df2880f08dc203432f87f60c9a101c61f039e0cbc1018d30865f187c30781cf01322c84022929724da0cbc95d838116c6192c7108e4d1d1606340ac86618a7e3cc440594448c971a1c307809916422d8c94b8e1a865f11040e792970c3e49b4101832f1d0a38842a2818d0d123a5492292b31c99101e3078b21098a18f41af846e865f187c0e78203252e11fa105c51704861d4c8fb4203813201141058202855f4914321420b880e3022101c60f01322c8494b926d00ce4e94203846704060f9a0e7c61f0cc2082c0e782af24da35241fd8157028b05143418d1e855f3264105c61f0cc249b4033860f039e32ec197838100321a0410588e715c60fb40388f368417082c15787fb0fc61f6c3258e5a8d030fec51582a8865f32ec0e7861f0cc249b46fb83fb088206340ab8887028a1d0c96a41cf8cc232ec3408dcf0c3e0e048d181cf02ae0cba340ccbb1b9e187c330819f2346073c5b181570302) (ReplayFast.packedGroup 6 0xf822d1d02f00da026c02693e1015646942d188e08be704ac6c545db8322005422785da8bdb373c26e8dfa8b53113c2098e6089bb113c0078df9002a19e46ed813d9bee13742028be50b5612bc255813d0cb2281c3b48f07211e17f226ec405289e1372295c5a90a55176e0078eaa8b9f08d48d980af009606122d9c4bd28c916a6177882285cf089417345a58e1e0ce2074c0610136474c80b915704aa098c81b905d03b203a22d1c469006916463f794788b0b10f476e4519887a14622bbc0151ab904068a48bb702010aae15587e88aeb0054752456d81ea3a0228cc4411aa9142e6da8de528d6003c28540f584921134306821f01ea236c3f4851889530dcc6f540a38952028a2b5d0b90c5915a66258549825635c22a1c12b1afd14de2f682048a4b112c2638159080e511228cc0011e850dce3e083730f6d049622581248a1f3b842008c78824b00e409244f3802a376a26fc01519bd137609e8f60896f467425b41f7825607da266cfc50f71078602493e1282207820ebc6a3283d01967d081d700c9124e01c92fa8773124c24583b8895b005475344a3865e4a9c0664319a79a0c649d244878b1618da242c2231d950cb60ad832d2322442223fc19325a645cc2f0446d9e4646e221acae10ede1c2419c442f82da4272214c0151b95106e1fe89308827104c6f24417801e37ea209c00f0ce237ea1fdd13f224d0f8602a824d18b90c165168a2f060a28a2139d05517b609ca12fc25f0ed90abea3e82ae87bf056c2b541f589860fea05ac1f5016906ee0ab81ba825f1ad409743dd899e460a0efc61703bd0b1636082c481a7133c06943d58afe1c6215cc2b915e50efe0218e8e825f04bc5c7436d82fa13721b0c2b7180d0cbe202856c863b1b042424319878e2a9a18ac8c526610c460ac818718a509ce1398a9481a7034c256430d83a6197a183c6a10d4a1d2a133c56908e10836545820d1519065e133819684f3063c0c68d3284e329e413c827114bd0bd615886ec85830ffc76341c983921e743c58af6855f0bd49b782f085532df45b38b6b06062da2151ca750b9e29ca101c37f0311077e268946c82f305e488187b8839f073c18292da839f2a641888aaa83932b143c18ac8838f0f742ef85d515d5065e0ef82610cb905d6507817506060c5454c414b86fe0dec32e412d863a2d7c5a68b4e81f720447eb402b80562f4c18c8bf1060a2fca015c38329922f4a007c00f00561882053c7b30f5a304c910402b8056026430780fb014e16ac5bc8a0706c1029e01580fb013245dc266860f014e4e7c11b817f0e8a540c09682f9025a0ac41b689ed06a904b61a9835105aa27b2053c00f039e30ec053802b001e39540e780fb02960d9c102809922ee132c2668269235a0bfc2ed92ed0b420e9c279848f054e2d02053c00f039e00ac07d814b01320e0405383671bee36cc6e68d111bd200f41ff82450259029e0078e55039e00ac07d814b06ce081404c838122ee0bfc6d9821d05de2eb40538159167d029e0368099014e030405f8527076a048473281c681f700ac04c917701f6065c11b92450391065e01580fb040600ac04c917701f616ac5bc87090c1e50940e782351e8e498418387a7298a52c414840fb839e003c63780fb1bee003c01592451be24e7c6af8de7013245dc25d816b0a8e2f9c2ba8dcc81f7003c07d81cf06ce0814015809922ee395417f8518825b015422592b50fce02da07dc00f00560a8c6f38d1101f64e7c9228d5f1be204ac2a3839281f700ac04c823524c20d7c7a39177094643e4243400f805602640e7850f0c1e03ec1c082a9025a07d42cb8c391bbe343c6e081971b62193c007419783ea02641c082350582444c91b8549055e0cbc0cb921918aa35f2096c02b01f637dc09692450c8904b6154850f0056026407d83811bbe10f40e78c391bee10041ea8db122fa0c34687805525a6065c0968bd91b9600ec1348d5c861b143c15481cf187200ac07d8df708020f546d8917d040a37041d6830d05fe0efa1eac2a3046a343c91b91a71ab90efe177841a865f315468042af8a4a36341948d40855300ac04c80fb070245dc26582a9085e0de42ed42a9805603ec0a58df7055e0aa216bc21d001d0aa601580fb029602641c081cf0552310461985a918690aa66fb802b01f602641c0814b08021a1c70b8db927464b14a3a41ff89e218da0a5c09922ee0e04307823524c2444c83385b1282903ee01581cf0a1e052c9cf823701f6377461c8d5d007607fc6fb8f470aee488c2b78ddf18b6372a0ffd2450d06378a07dc02b0296491411b809922ee03ec0e4c577085d03ee015814b248a073c6fb80fb0d06312207dc1c91bee00ac0a59245039e1004321809922ee12ec11b939f24c20f8407d846d0e26005c6278153082634548d38d62839300ac151814b055e37da0a5c02b0132073c287860f0296377461c8dc103fe072468782a91b620b5c6ef82750672133c7e3824505de18dc21483bf0e66378a16bc055088229f429b93b925be0fb48ac8dca85530b0496682a8839337746e080990c1e0eb415184bb0c9e0cbc13a84cf1f8e18dc1df86a10e6607246f18dcb0a860b5a197c2a30c9e0eb425d8ddd1b82183c6ef8537105e07246e582d787fa00f416b41ff8a1e052c0e78c39005637dc20081ff0553377411a84a324c2)) (q (ReplayFast.packedGroup 6 0xeec13c8399038208c4932825305da0bcc7b292790d5253ac01342ed80da368c0cc93ba84f3173c6fc41ff802a377407d8e0500da479c1cc823124ca094c6d181990776113c76993bb05e63d949b2942281f7173c769407b8196044400e94ab03fe064407d909900d2014c7f0825b002a00f41fe83af034214e40a5828f0c06078c03d87d32546377a0ffc01504f103ee84c8069002e008c7f0818b032200541fe819b04f215146ff867901f6363c30381c105da394a07dc0c104b60af4783828f247a0b5416d83830a8a005497280fb03fe35da07dc0ff020a054c23980fb037909e60c88ddc84d737fc6d3421780da238429381210ce60ed2108c0151bfe36420ffc60705d904460888d1283870ebc96f8871111e130c8dd9202822300746f983fd064d032e227801d019632ec1fe800f29f9032e065801d197637cc088803d07fa48ac3f187db0fbe1f1c7918855078615bc0ab8545245e130c87587130c7e086c11982112a1904466f98ee707fa10fc91740cb803a21ec065401d803a36d2068c2f308420eac06892e8803b30f4279801d0222373a0b9d1d7016d03c668d91a71ad10076279801d02e603c46e788e124ca02b487c90bf04620a0c5ca81c31ef204e4a5580331cba286450b830305fa0e2c5108a1525a20a9a0f7c12b1ac1070e2d1840521f20c947694173803a03c40b98dcf0aea07bc00a8d3f03860054026817b15b237820f7c0150cce3ab20e1c3290aed05ce00e80f11b9e52ac837817303863fcc68e41c3a452352a0b9c173065235820b9c04d02f6425c56c8316803b07bc00a8e67003a06440f78015089e00740078e7f1cce007465d81ef03fe05cc0e18d3083ff16ac69880390882181c11394b911b61f6c1218f25205209e492d867d1d0507be26e801c8387089ca1f41118222113c09ec00f1bf1044633c813c81a301b404d84c909560ce4308933d1ebe1484088834908d2084c02885d2819b01b404d83790956520c974401d9b9e13cc00e80f11be652ac06681c3197637e406882170b0a07fc0f783d6842f10fc1f081ff813607fc04d826b205e0f2410b8f651ebe0a1e15d945483ff123c244921d06d244bc2c181fe842f40bc7b383c883ab10fca4b40d180da026c02784912136085c2c5858306d2034401a81d50c89070e06681c3062d09ae1f680391232114c10d88710fba42740a9815d223a50047604111899204420e1c09b099244bc90e8611099201b404d926511c24cf41f58111895614841b4873f09fd033604d8405065e128c81792e9225e169c066809b065e44bc202902f0b4e16bc97484a3095e18641af826b0a9e3df42ce40cd8c321a9c0e140cb99d6113ca79401d89e603c400e81111be637ec2648ff31bf23ca40668019254d007600e84df019612b200ec0f1003a044668981c51975007600e8111050d09ae6a18ee68223113c088830519d10446119941b28421d140888613243a2d240be855904660e741b1826b26e20d32143ced30c3a08cc28c88d31fce114c21d839f07f500766f9801d050e0c1618b909706090e7e43982cb10de3c9401c9500862f3fcc707428788021014a7080cd0b0e0c5c247848909ee13f43968739054e30647c985a908ca11441cf8287153911960b08a3688031464232803903de141410d84011231141639c81ef0c7650bc90e850502a642743ee887108a610062008df688cb1eec6fb401d99d200743218cea8877354c3368d4e87f733c43368cee84d74d9c13589ec87c31d0c0f7c53503de440490e92ca873f424c2fe401d9e5203342c38317003a123c244872d07f50c5e5ad80cc862314fc67243059a96367489b8eda85db056c26182250a5509060569285047507ee1bb8e9f07d503c60788db48027058c261801281e303c461e41d5a9c201b431040138c1a088c177801324ad03660d280d8825b06340e540f19b9e17b427983e101e2168c2028ff281e3373c2f683e109e604b407841b58e1a1692096c6670a8a113c27983e1025a075409c864109aa01b493288e104a608bc0c18a37141a156c290803326ca06d497441d58cce13cc1f0812d013637e426a823327420752096c667025906d618f83ea825b113c27983e109aa15547f3806d01361904470812d02722874019861d036a149a096c06d1b46238404d804f295200d42938121025903c633380f0825b4ba41f58405075503c626a80f111c2062c120812d19d2072c6ce412d880a4ba4090902f0b5e0334096846503f6462c25942418cda366c673854502563ea20dac2bb02420fac2db8483087504b620280cd0b0e301430040f180da026c26a804f030e41b417684051e5240bc72e85af036a2384483918b234a00d41e580f104820c5c096839f0e990bb626a906d030e190417688e1120e192c1828e5d0a1e10fc1254305813601b4027803509aa41b40c3875101e2370c932831105060c12325c90700da026c26a83ab07d60ddc0ea8703145d07560d6875103aa48c2176c4d520da061c2278fe705d9191602790ad107a47c4a6381048c430ad41598f5a87c313cc31083e10cce352ca2d866d1a910f8627986210cce0f84a2d8df887c310fc87c850f07c24842310ccbb0c42344c01c843f0c1a093453688da8c43199c31046438cda339a310cff309e637e430ec405019a3ca42c3801725e253aa1f0c86f1e4a) (q (ReplayFast.packedGroup 6 0x89c002800102e509be1268481044e0014797934684d70fb442140d985160a441b780d884cb44e415386d525d909667e394ea84a7518c730424fa4061fa490940e9a52e03a2125c4c30659076e0b084848127076c049422b84da08aa123c433282908669cb800e842f0acca1641ed910a003a0e2c455001d070622d800e83731164007414d82aa26a20a4c3d50c71047623d83be81bb0fb4983407f8b161254856401599760054093807f01da48dc10d8c3d1b6a43cc3f48801103a05346e1939f0cd237e203fc1271ac230f40c690f3025603243f881550fd21fb4520847300fe20044078df501c605240dc8c7f05fa518200ac01527d6049a066c26505f606345238b831529005668980dd019a37dc00a8c3d1b9e36d48be803d07fe23ba066c0dd002a02643208045024e07146fb8dcf1b6a467c6ed40158c82033400a811d1bee36d461e8ddb07f23d1200ac2050c82005413281c114bd0336066812681bb344c0f6812701da037461e8dcf1bee0ffc07040dd824e03b406e8c3d1bee376c1fc80e083db01141638f5d0436370c226860d03d90846207919683db056406841e18a9a2e2a0e2c2892662102c99a93070741018e2078062802b00541b341c1802a091a0ddc0151ca905e600a868a828f00547614127802a379208fc0151bdd047604c804d028e100c97f93350912047498384b281f733541ff8c1681bb01347b790be819b455c1d1841108ad024e00a8ebc80cf0054715401d8822078200ac01504da085a00acdb5003a093c12c821904220ebc00a80931bea047c6f940158cda37dc058817901f6025c1f6801d0ce200540e28ddb1bfa019c64e83e9095e12ac2d385af0a2a38347be80dd1b86086c3b380cd0d2d03ee0bc81c10126374430690a0812708640f6824b0126536c6fa409383da03ec12581ed0cda00540e0801d1ba637dc6e5819303fa10340338c9b0fd21f747e58d5b008e024c09381ba849705e410cc6751b6907b633a8db504a619c433680b1003a07b404b83ed09e6019c6fb82191bf907b6338866d03da007403381c11bee092c6ec42538ce219d433681c5003a37dc2ca801d1962137c1298cc284b3113c20b81c484a7103412c417984a6007206ec01d03fa103403381c5193a0fa425784ab0b4e3df415e86e50c0203740bc425980ce0862129cd2b038b07146fc424b881a08661f484e107cd071600e844f155a344c00e84f30432535c93681c481f7070407d421984325132112c231297d086665d94d7003a01142b284f2842f113c28542118382373a0ffc25906c2530a0f6c429038307b400e81c109e649b46fb41ed89e600740e0844f001e16fc99541d58f660a420e1c061017e066c7b490371f82098a0e0c0151bb60c6400e417ba67a0ce20b6c26d11c608f48be850081f714fc73d401d987a0074a388c3d01f619d400e4111994e11ec67140fb889e105a079ced5221e367a068c2ef031a178c3f492130016002442782188197153c14c90090ec612bc255819d2686032a066c5e502f1032e1b887bc80f746fc29340278672132c24e86a10da2445a00ecdb5089e007401380cb00f603347bc83fd0776005420c81390be6286a066d29501360eec227819100da49944708da304a603cc11a80af019a06840908f0525d20c7c9498b0101a24cf427a833881a317bc14840cda366006c11a80af24ca163c06880cd183218fc27e83dc81e74a540c88f79027237ec0368da305e2199c72e803305de285a068d33d05e501ee0658027003a01ec068844f001e03ec079811102da0f5c2c292df10e21f74975416d8ce200f41fe816d10e24e8c3368ef882db1f7442987fb078605b42b794211cc104462278413089e0ff42ac811110e21f74a5d8f2b0866118488f4111a7463b7a079c0f3087e113c007858481f70344227841319da113c0078cf3007a0ff41d7831125be21c44378853078615bc88086031ad903ce39c83fd03da14d496f8b51083503461fe80f31456034400a844f001e3a8c07d92df083621c410d931d0c8d03ee00a900c81e7005466f80d1889e003c1dd80d1019a508465d8dc3089e003c1fe8a2b02da1fec3f187db0f8e3c8c11185710b920ff4647893081e30bbc112950c80f7007403d8df88197344c07880cb004e00747bc83fd234e01541fe92171ac903c6689801d004e032c078823501e503c600e8027019610b407d823107fa37ec08880f1002a00f41fe867903de37dc6ed896b0b5619f4121925b1bf9044604c8275099200f41fe817b0bba14d42a7924916ea049c3e19375020503ee0658027003a03ce91b83fd01c3469c6b040cb803a32ec1fe8097089e53f400782c280f721ec65d4027822201ec2ed807b002a032c088801d07fa113c01380fb01c222846ff921110de03cc8d9804b04222af46c640f3802a03cc75d40e181f6009c1fe80e12366012c0e0843f087a09aa0e0c235015e054c932825300da368c47081a102420f9c1f58fe7063e070a070c0fb004e0ff40ea81c101c209e20e0c027038103866ff921101c236920e0c0990096085a079c01501e63ac207dc0151bba4994129806d1b462384013844f01f60bec1188ed3034204841f383eb08260c7c1374027802a0ff40ff80270382173c72e8ebb28ba092a0e0cdff075e07041089405242a484213cc7f91b55009e03691e7089e) (ReplayFast.packedGroup 6 0x57404e8073001e183c09c81730932060c06f833900de427a06fc90312aa24d406f87fc810f038402180310c1e021c10580990672469c037c00f0c1e0fb41ff83f3038a14d414c806f04963b4214cc24b1d49021e007930707da469a018c2990062536c6cc40318532010c01e807301c2003c3078d99194e112c04c833909764b4c0c987eb0fda217c44c80311b2e14ec28b87530cb216641e78d8b00de366c04383ff181e35c2018c0e1001e183c1b3859706ba35e4018847f1b410b462af93b48533010c0cbc0b11a8e067c03981390df905560aa8254822714ec0cb40439ac20384007860f02260a640ae81730085047629a83ed0389010e7e587db0fbe1f8479187f51ea6010c08e8c728087010c7e587e11ea61f7c3fa87db1e46047400793d51d49010e021916a82e7027498383ed15c64f440c0817285330384089800f02aa082c12a8c730ca206343ff92c118f9082e67183630ca233b20aac0e1206a003a089c0e105a20cbc0aa800f07ae02743078fcb02ce1f6c3f08f5304163b3c753847b22a24a442b785350225082e4348f25001e183c14c83e525223a920aac60f18ea31cc0c9853b02d612f4105815487af0f841eb8ce487c34bf46ed43d799c6337c20583d6865f0b4419783e129b631d21f0c09d016203840cf814d004e0f16a6d8ea6865f0384307832f182e31d41b3859722a6314416b8c4a865f02c4070819f06de337c0a68027865e009a168c0e100be111c02180b11a8e0b440ae916885a302c43078d4710421fa440082d101320ce425d808a85a346e467242999e4a14d430781932296082c12184bb23ee0ce47dd8ffc82ab11ec428888d078a0b44274411180aa3f2c3ed8f251e464072070c111024e11641f680e082974f8c7e540c997d231d2045c0c902aa06340454111987a373c1f08111024e052c13c82991b150f9622581930a7612f4559914a85333a246b8414b87c2376c088812704f2052c7448e348297059c8af829902963a24719414b9f961f847a98167029610541f2847b238a4be46fe43e59d1238ba14cc05f17d23a247184279970253f2088c3e1024e044413c8d9d27d635c433d8d9a84f3049c1f093eb022209e414c8ed31c6a3b8475583f108610a6609383e1022209e414c83e388b2116c1f6853511210a669f58e2f0cf63b42088c2790222225c22c845b07da14d46e18d611bf243c46f94111994e09e46718ce9022205ac9f58d9521fe471c42b8ce51ea640448e28cec84f30f8c13c80b107ca455c0bf8d71206a351c0cf829887cb329c13cc043016209e48ab93eb02fe40d40cf8d47053238c47148e3323720fc44018855258638d214cd01b053109e66748cc50cf6339c13c867f19d90f8e22c93eb206a116c1f683e507c6329a1f2c0b10132455c44b862b272a13ec6e182ff033e351c5d58ba706060c245d4857b17450f8e0218ce919ce33942b983c308da21421f0cc3d07bb4f5409343d9847e19fc63a8c7d0aa2501c33d8c7687af474486243d58c6e0cd6307858718260cd40c443bf8d9a2eda1dac60f0bd617c45bc8a070d7218da1d5d3b11ec64bb217fd47d05fe0ce21d0d23128110e7e3078099225e013420192ff08aa3024038832c86931c4c17ac23324c10b663b1855105b101be2d5840907ca196403790fa810f0264307833908b2116c11a91b3083a3d1c930801706e20fac32c8a070f4a021a130c0390e3615aa0eec8eb1069065e10587da832b0d240c34071801e183c04c833904d220bca0980ed009601c4a7a847908c648c41ec93e103ba065495840718c1e003c134855700fe504c04c833901da100ca048071091a134c23c872723ee098417a81970f71077632c865b087211e40ee81d908c600d21bcc60f01320ce441784c50aae53d43d2863686c3183c28e85230672242c8fb43498c1e3d1c1a58636829b003c30793eb210a4f540a681c10e5a13ec1db836119560d247a3435d8e72154c281835d24410c8e307809906721324191832d88ce0cb21b8c6cb0ac2164a1b3c60f01320d9c19c436f8c1e026419c915706cf13bc0e04363a022003a108c42b06710166007860f04220164821436198260cd492f43499f060a0c8fb428988123d820a6c60f0c1618da06dc3491825009e0c080b1033e183c007926d0512102c9989291296616c456d83a70b42053419c83b7004e445c2658ec922723c2425080db1806361c65794db1b5105364a8814d12c50d7628185072572119c24e43498ee6091c15b8fa0865f183c00787450c6e49b4144840b266201c494894b30b62164c35184a109664fd48fb432da5ee121c24d420b88963c94434820b01710a661368a530aa6138c2cd4083874e020c5c187630aa24be4298852f08d62d5485e419d84da067211fc2450326112c25e80b9219a1fa2115c473281105a6447871b02d20d720ffca4304fa29320cec23f045629fa0bbd3eb02ed052e2a694ca81970a648048121033a052c0ff843701950c9e17783de864b185c30a853285b30b647cf843310c216442974319809e103c3e7948107950c5e07687d6862b02ac2948f5c86234bb49f0840f1d410c1624883e285fb153494842f38ec615448f142f1a4da0c52176c7630aa21ef2161c20704a10a9e26a816f17950a2e97c8e3884f31054a59417388e631fa002c16722e90006226824d0902))))) (q (q (q (ReplayFast.packedGroup 6 0xffc8ae91870ade078c0ca85d8817702ec63e40df9dca02ee261818d0a8e43ac0f8871305ea370a059c5ab01bd024e0138007006204f4001854d0992501c049930707da52ec3e981c1008231e477094fd256a07a471a4093827a0bf40014027800e003c01380b10126351c0ab90d9089637d2049cc75017631ca043cc791db604947694027800e003c018813d000602c40cf8d47004e183c04381b903820cf447e84ef114d021e20494b30511009ea6d8eda801f00c40434007806204f400780b10166001c043802704da024c04c8f7904ea03c49cf80830212044c01e81e907fe4ad43e88f25031a091495b411385ee09b4628838705de08140708bb2821331dc5b78e5b00aa06341c38245043a45f407cc81f104d03c60188df8812733a467383630d0a33b2013c031004e04f2003c0b30062003c0038087012603e49cf8f7901f600f4078810903d20ffc5e18df482133b640fa8e5a81e300f476880f11d9d03ee63a8c5103ea31ca07ccc791db63b8401e80f183d20ffc5e14093982e3394673803d01f6303a043c0870279001e0188003001e03c40038cc51c6a312c7188099273e3de40c9805525a6112c8bb8dc301261fa43f684bb02b60cac29d888f101e4ce427240078062001c09e40f1a7aa04f2059c031016604f206fd31b16f1022e33d8df6806300c40458041260a1f8c3e387db045a136c8e6408b824e00c404580df01e238cc11388c107da19dc14540f1824e000c9ea81270062186ca7e83ed260e0104303822729721f8c3f088b71ea630f455b92f91da23b9438a862d02de0ef48e240df8062037ca6d8e3081bf049c01880a38c3609e2045c0b3024d00c601881270116037c05140e1a2fa30f206fc00f01663de411082450c0e063406f896d256e3b443f484c302b6478206fc00307b231ca059d3db0005028e04581270062000c60b896d27b6339a045c127010f4f540014031824e009e6da8007801e03b465d4003824e003c0138003000e00c47338eab00820d8c0c6815725d63abc3f187db0fc21f1c791880f010e3a9426185470b0207c48758e2906923942043c86703b63942018c05f088e003c0188e7f031a06bc9098e790fd2219c400881d03b63922003c003004e049c30d80071cce063497587e30fb61f843e38f251e46136c7a980871d4a4164a838eaf00124be405983ed29fa091471440878c36089c8e68e2901ba53f2018c04122d5001e0c680068007021c01380b11a8e00c441087e90fba000c0ab87fb0115000e0588d4710421fb440787e90fba003c9758e7f1cf6055c001821b06da444c72486951d05022e73f8e7b014639e2043c0b11a8e009c0038031878a399a003c4471042001c3f4402d844e21941664027805a037c0078f79004e00c4007812701e2022c7528e51031a056c043408b8132111c045860f067212ec070818d1ea2056c1ef84070b021fac42f82ef0a12094c73081c507da3e7a070ce57031a3d440ac82ef043a0a5a045ced3064e3972018c127001e03b471a8e2901264e7c261815b031a370c045803107da0a2a06fc027005a049c66a8cdf19d20ebc2238363031a3d4467687e90fda203c06f8ce30986056c01885470b02332c43182331989037e058836319da063400788670702332c15782ef071625845f189b4804f003c0168cbb1ef2037c09380270cfe40447574027801e3de422383b1031a37cc261802681bf049c00780ed1c3638a404983af088e017c06f403189b22082016ccbb005a0384089800f006239fc73d8e79273e064c29d85251c9100c6089800f01e200c47288ea703ea3a92018c0b11a8e003c07888210fd2200440e803102623962018c0b11a8e003c09380f10132047430783390976042416b88210fd60b2c3f4888f0fde111c72b8c510a7603e4018815b007a47cc82784e5094a157a084d3eb0211047676983f51cb904261bc81c081e34e7c6fc40e181c200b465d8113001e38d47148093273e0c9c6e1402d8212038408980f1005a39ec70d823f1cf103c67538ea5047e38a2016c0e10212044c007811d01e2017c223802d1d9d03c602f8447221a03c43f4411d80be111c7188093221a181c3f7803082273de4007410999ca337c02f80e1198a44343f4844b01e3131c86640e1824e003c0768ce519be03846748b810c1e017c0c9844b221a04243f487ed0ea6200444c80f10a5a338a078c8e703d50386093800f01da33940c98cdf10421fa400780ed19aa112ca4540df8c0e093a05dc3af0175028e29d816f00be111c1d88193097a443415580a2817721e44348f25214a180c1f240b9813a058c1ba408b831a111c16c840703e238e2043c245043a0bbc40f8297017101be07882e680630ebc85a40278c0e088412290cd21821fa405d400f81c2003c018802700de35fc04391a7031a0fb40e593071cf1021e070806f006235fc013860f19aa163c73c8543234e04741c9406f806235fc0cb802781c2009c0188d7f18be003c0c6806f007e072c8b58e7905fa399a037c03118be0384013815519a9009e0188c5f0062021c66a8e7b1afe03840c9802700de39e2013c031010e39ec6bf80e10162067c263808b029a009c7334087806239ec070800f06de4a5c648915725fa39e470d8e4902a6129c733406f897a044c94140438a762272018cd6101c200c40218055010e) (ReplayFast.packedGroup 6 0x5a4a7e40958052008463c80550002051c0018d9d00323f3ca0593fd07da3aac770934d21e5024e1af8d92810f021c00c844d049208b42be4087828e021c049801900024ff47e98e7e8127000c6ce4087803219bc770400180420064098801900b2000476940598032486c916402980020066010823f1bf60074007801918f200e49d9916b1d5500660108dfb000a08fc0078087000602c4307809307021534a0d8059019600a400c890316c2025461680b3092227440ee9189020e041204acdfb010e003c0108005047e183c049941b1b86088c0b0930708060fb48f587db1086376a049cdf3004230f46fd800f047e024c20181c50a6a000c01c922b0fc23d4c6b0822b2885024e6ed81af1be5021e6fd800f047e00840028087206a4ecc0494087847e37ec0078021000a4044554801d010e02547744087812e0084002823f1bf6003c55481b903820fb4201854d010e07a475481af1da1021e6fd813f010e3a9204bc021000a08fc6fd800f1552312c059868518ed02563428ee0810f058c8c3405f8806009e027810929cd0086010823f02e637ea010c127272e373c0018d61004e017c0fe80b10b7e025c1f681271b8e0254320804702664e140108acd01b1017e1ee8ddb00be093479687eb10be3ef46fb40279b6a009c020821f226a09143f187db0f8e3c9426d8215084a5412013c0b7047e000c04380b70176032401382191bf503763ae94f4804f009c064c00f1d01009e10584110006087c0138edb02de4d1c97c87e11dd206344078580817738c40338e1b1ae238dc0d1801d29f638d205bc087000603d471880671c3635c480c81a31c5e53ec1378e34810f000c2848127010e386c6b883a3203211cc08e4087824e4e5c007856c804f367473f90191da5001661e8005089a02c46a38026800b30f46fd800f003a00e400180b71db6367404380051f9e049477083ed181e38d205bc0df0c1e04f400780b11a8e067c9d981c111fa42141db83d48007000c0888c3c80cb4f6c09340638b7e076c1028a108007049c9ea812701ae03cc001812d0c8202ec05b80c900a6017c2118ea718d2064c9e5804900c6019404890471d523e2c5278a550b9a295a064cbe91bea02ee064812701ba4bbc093800301924a1c2a684c901ae4c1c1f680ba8263000463c40b7825a113402a8131233602da098c24d025b04c4064c0c9025a3a92098c00301e6059c01f809d026209048b580d7027213246348ead0256007475594ff11ce060449a4241826203cc0b3812504823acc636844b03264362120c12500be2fa476e41318262000e06480031ccd03ce6da8ddb02ce43f2001c241000638a4064c03f22d5000e0798fcb0fb6216c1dd8003024e092c02f914f17d203247de83f111723b72064c05f0191092e0798fcb0fb63c941dd8003024e3ab481a824b1d4d032609380b1012e0fb4983812701924fac76c40f381e63f2c3ed8f252382049c7528b81221d092e126914a81e70eec001812701ae2e040794241848a3f2c3ed8f251e5a0eec0018fd31d5908fe08f813d803a04f2105c01d1bf507d629a845c83e319ac6fe41eb801e37ea09fc60f027d076e0f48db4832f11640934173a72e003a0b4d013028d055682a828f1c2d053617d82ef05fe2bfa0a5c38f070e1c7a06fc0df1be50496092801d027a003c9cb80b10102239c6e18d4702c230f411191eb0fc61f6c3e38f2303b5020600e8df8800b007463c8055027a003c82193fd0a6a02040028d9c824b052c007812521f232ea092c00f003a04f49cb81251db633a476980ed08de36720a5c00f003a04f49cb81250296239c87c8ccb19ca3c84a3a414b803a003c09e9397024a33a407683291b39049663c90f9182d037e6fa81251879010e225819300864b4a049ce2f035e38a200ec01d013a186c04988e3047a003c09380df1552081452e80f181c236d206fc01d0126186c093800f05e2376c7788db48127007430d936b024e052c0aa94df0fc61f6c3ef88b71e4a0b2c0a680df00aa05cc01c86070c364dac6fb8df30126098433b87131b860bcc6fe40df8c0e03c406f414d803a052c30d936b187a01540078127208614d4207801d0296537c3f08f530fb63c940aa814d1be605bc8308dfd0e2a471456790aa82ab003c00e861b26d6049c0b480551ff61f6c792815502e64c1c2018dda82e701540a6415582aa09ac9834169829630f20aacf25029b44346fa414b801e04c69cb8126823b38bc8d58e30821312341e540f198ee19dc05940df98e631d49a385b30fb502ee616814b18d100760938cbb001e186c06f80f1003a042402a800f1be636d45fa867f1bea37f483080ba821331cc625823f0cfe02cc63a401da7d6090400e40f1801e4e5c076845907da02b485f845b043608c40a985351b8630f402a8df31ac205a43e9915a81bf003c30d850d001e013405880ed058e42fc81a845b055e370c1328d47033e13ec52c8a4b0612292205dc67f01764be433d8ee4817719ec007840307da3aa416c8ee48167003c63e92f907da0b6421140379ae238c401b8c4a8127181c2b54031830a2cc2013c15721b1003e0018dce800f4f6c6fb4003806204f40018007004e024c00780f106c602cc3078bff02ae027405d81b903820d841f6915d0ade065419e40bb82ae1fec3f0880f008202746f980df0176)) (q (ReplayFast.packedGroup 6 0x2ac277818480e3003c02693c5001e013400090f90376385c9d380ab2766006410283ef00e23984842845b08b2404412984b7010e183c1d680c1012a025c053875d0f4a48841e3883d030a134c2318267017a063c0ff40a7905e53d204bc60f014d0256330865c810f06ec007801900e239840009011009a4e9c87c83ef040a385c04182b9018614e482a4083800240448428019009a02b405593a721f2026404091b5017e098ca39802305624b841be818500fe0a8437681050f7212343198210810346fc05e8526803301340009001202e0864208801880e301c40dd800f009a4e9c87c83ef040a1de404c83a702aa0eac0e4807b86fa0622038c1bb001e01349d390f907de08143bc80ab013206b41d583a708b640d40aa818500fe1d2c601851f0722148c32a400f8132003c309835f0c6e003c3098099000201c403d81bb06721c241af81ad27f2116422d863b0be2179c11a865900f2155c03587b9174200ea03dc6130d4e08dc397863d02924fe2038c00f0d4a1a7c353809906d1003e093800f000213048428071046a02240f6915308b6116410b91b3206a13ec00b863f017e149c18f8b0102423c1414885f529e101c6000800f1ef201c4022806106de070c03c4071801e000426090351cb2385c8428099074e01c49ed845908b6015403c806b007654240c781ff017a09ca02ac60f075a030412383b700a901c60078001210a13041d390351c2e398404c820507de01c430783ad0382091c82a83b70cae2ffc60140718002003c2609085206a01c203cc07b1ed101c61f782051c2e0e9c03894950b4236fca768bb880e350e403d9054801f003c6e14031a4b21ddc00dc37d0185003e0008127001e18443078433273e4f1400d80171ed202fc0188527024246fc22c943507d601c4638825880e3324420e4031801e000409393c5002e02fc7b486110c1e00c49ed927907d6148422d4031824e00049e280171ed2003c05f9371003632449cf84330062116c22c85210932107423882588043008403886490f062ca2038cb2d1f5a2c7a018c03100024f1400b80bf00364e7c11b845b0c7e14843a08b1918b100c6000860f278a005c11482b3017e4e7c11b862f13da40447da834c801f049c04c800f093e00c46e14055a56218da021c2a1020900ee1148069034207e2018c23708b618ec39d8556801f026419c80310076010c02a8fc70c6e003c80884d2801f000422d93db001e155c3a583070a3a1b0c06191b51e26098ca8485fa80ab116c22c82350c7218ec2fa81d51f6d010e04c8001067200c4007804300aa08d48d98459042e53c400b8639063e18a44704055800200ec6e0806d03f62382007c001252e0184007901680870f4ca78403b80024f1400b84d3017e00de28e845a80630264000833903da070401893c5002e134c1b080be806300040dc81c103da026419c84d30a1240441b0839104a60e9c05f8659287217ac0e440278c1e08dc86191390c6d008658786491615007644990ec80030004689401980c202241bd903701210056011801701fd003601d800c800b00147178001057d00461078cbc800b0014639400fa37e03a429340058cde049c9f58ed08003000400e80148003000465d800f1bf202640028df307020052007c001197600446fc800f009a006495d8df51b6a00546e1826906de0e1c6b081f7187900660028df2801f003c00ac005000202c46f980151bf500460028001016237cc6fc801521f207aa006c12b01c900160028dfb001a004409380ed01321354058800f010208643079413273e006413a8083006201540108027168a0fb4976863705b243a2018c1131895008600681270102135400780b1073e0034093808100224e7c076800f0432504c7148e5101c2056c0c683870041006600c800d002202049cf800f0432049c07684d501f6312a00cc081024e183c0068011001e02c403881c501320ce426a882f2826100ca7a87530976010c6fa401180f200746fc800d00f2003c02681270022026426a80b10c1e0c8c87c94130672081419693e125fe4bb41f68335006e49146a3819f01c200640184079800a37ea008c0051bf6049c26a800f043205da002c00d024e135403c80ed000a455c44b8184800b001400884d5001a01e409380ed0fae367405487f118f1004626a800d00f2049c07687d7031a113432080990162173c12a9153046a021c301845b0a6a025402a90f322f61fa40089202812b317c9478c2c810f117c31c863b06860a3414881a503a6081c0a485f5093e155c22e407982b61134006800500f2021c71a8c4b00aa43cc62187e91ae220049cf888b1b85021e04383870492190405880cc810f0034261818d239e1fa44008fe9010e0b4c6e14087800a37e203cc18d1b6a473c3f4881d001a201c10d84c302b6200480a4059a64e0a7c16a82908053134438383388043091410e80f8803305c40b58d78801b000465d40058032003422680050033130c302844d049e0d5c00488092a0d0016008917a80070fcc1e14001824e000402c8002800300046f94003804230f2000c0010042001400c844d000600a461688670c1a31440b0822301a100a601487eb05961fa43ee803900aa00840028001260e0fb403c81ef10ce10bc6e14029a1e60062000c021000a00040438029028e38d42a680951cfe) (q (ReplayFast.packedGroup 6 0x3c8c8e440d98002003c0448c3d0b1210ba068c4490eaa1504a3d4099946e051c506405989861c542a384928063000404d82170332026415e80d1035a08cc14d839927420d34064841f0c2216d2015c00100da23849328527020a0484782400f9976049c00780ed00b200c406c8eda801f026c00080ed08b600640079153236608d406c802a80b3026c00081270a1232ec076814d08b600640079153236608d4015c2fb002e061417f8059017e4214580802a829b00c46fc410581360c7c241810502c1037e000819101bd04f60aa8000806300c465d411380020ccc7b440698002085c12d9099018601a44614093829e030a018c127000203b430d82170112116422d80d90126370c94a83170462056c00b8f69213202fc2938161029e04847828113006237dc0a082c28063000422c845b01da03640498dc3252a0c5c118815b002e149c05f81211ed242640b08f050226053c0448139187a16fc2ab8779073a08942fa803103de05349c0813c8063000415289f30d3e00c20a6cb270c4e2c5209ecb110c4e2c6a089c00101121a4c20e85f70521036681a80248127026c00082fb05fe0224076845908b604e430d8c3d01b20eec0a6809302b6061400b80af1ed2426405f82810506053c14f841d0aae07bc0b081630be21ebc09e81131645058e00085fb0db21634018c0310f71058600094350ace056641780c88127026c000861b05f60224076845b027230f48428dfd0e2e056427d80930a9602aa0acc00101360e2c0f7815916464dcc0c4876b1f05056600082fb03de0e2c5978b230f062e841d282e1165505360008459042e01b49ed819111c249942938df702423c14a1a8483019220bc842866281b3000404480ed02720364000809b01da022461e90bf1ab60564095814c81b3000417d845b01da061427c84ef0192373c00080d90621056e076831482ab3da414780c300d214e20a7c2b52301035604d87770e0e035200ec03900390526000808903a230f20a3c1b7146104fe09f8b0b0baa2c9209fc5c10b962c2209ec2a906360c841878bea81c300040c8808901c204c209bc1371616171c58641378b96177c59441318aae116a096c5c10ba22ca208ec23328421a5c2ab410783e237da031c22324f6441442e4013844610bc89d87db1b363c8c00994751db1004e04d8127202253a40098ed08093161c10240459d563aa433d8e28806f3844a718dd8804b40440128df3006e012485f80ad0fae2aa461e8139030a0d2c102806322fa284453a8f570e2a00ca01bc037202200946f98107023a0114092c67f1bf904761f18d9c820f00dc80880251cfe3a0c33f8045820e36d201bc001004a37cc01b8089062e404461e845907da011473f8e810cca3a0a022c7f71ac100de00080251be604740c28045187a404409c81251eba005c6d18229056600da092c045027230f41a5833f025a37f4092838f143104b609c85691c722b5c71a41259eae41a40194045800201140e1406380e604e4719856900c5047600081990156455c00b8c3d1b4608a41598137202200de6fe83a91b6a0e3c013c1ef1431009604d8001202201c401b82fb030a173c1d382ff015602bc0ba8017004e009414f4037800201c417d8185015602bc00b8633017e00dc064411386262c72088ca1904fa2842024c0010822012498b410f800202248b74109833212d2083c0010322426407680df1fca005c11885108137026c0004105876e18da07dc40b187903e604e807302d903d610f88c681e72c942e38b2681df300c494818881d30ffc01c922b02de3eaa072cda306b23da206ec82f01ba41fa070c0d929e1037e808821704b6116c06193ab0a4622d206cc45b2766085c22c90850136096c84c80c3002e23949d592b107a103460da82f8819b085c39d823308be0e7478194370c26081c17290ba8197154c39c80948193026c19c409381260eda015c0af09f600aa05ed17d1b7502ee01e83f3282e0f6c841904f07820f0c0e69490816f116c09340b38d861d1a058c7fb20d601f2054c60f03da026c00c83350c3d01fe03f8ded1e8d029e15d8069045102660cd942a812b340c10d8f2b284e1f7c2198855021e18da025d285009603b482d408789921534043845480371dc40cd801a810f0fb4a134083a68e3d549da407fa4420eb2026c4bd25e9010e0398138804b0acc1144019824e0134055804325da006403882fb08b613e40c2401980864bb402680ab00e20bec04c8f79091a0064307863706be2f7c80882108033013400080ab00864bb407e848d00fe01c417d809905fe4e9c9d990f9003201e4012806b0b7600ec8f48ba10d560d7c0ba401980864bb402680ab01de01fc9d393b3015a006487c809908b606b410285510dce2fdc31b8611059e2942021c001015a01340558153274e43e400c820500e20bec04c86310c6a44bc22d82ff1b6a010c808851d074e030c12180948087029c0008087013202b4318912f08b2116c275804d015613bc2c5801921f201c417d855700f2020c011806b018600ec70582b10085029e03882fb0132013400082ff015a18c4897845b015618d40a993a7276643e400c82050182304c7d083890cb6090c04a8db4812f172c2ef8c00812b038410d809514c60c0c53a409597662ef4184814e810f01c417d8099015a18c4897845b009a) (ReplayFast.packedGroup 6 0x3da400040cd83360002036c06d000103260b394a48183003c6db40bd801e076a05cc001021212da054ced7039633b200fcaa9003d029e0078cc4803f37dc000800f08b602e42a893cb040a007c9d980a304a2029c05490ad1f120ac4159814f03f102a60078c3d027202a205cc00f014e4f2c102801f2766028c61e8df704a23db4a0680a98a9204fa053c001001e37dc9e58c3d22fa081400f93b3014609440538da31ed2098c1598f89215a04e40f7813e814f0004007801f2766028c128845b002e01ac1e88f890bfe0ac4131905481470004a5185bb00d63da204fc00f1b690226000809b01c901a6000800f014d018e000806b03a63da202fc00f05660adc1d4404f8e020212010c09b0002080c03d80c2803f116c000800f2796007c00c80ad03e64bb485f8aa9018208ec00784f9187a4a1419f834b0272504410285b9004200c4027805983de0442027c00f0a9204fc1648b088063003c0784021801e29d48be8549027e37da00fc001003e008484d8557009e0f3485684030f9e0c9406e80c88043000400780212796016427c84ef09f60f241d6823d081e0814018405983060082018cdf7001e238c09c8c3d00622c4c05e8b048063003c0548c3c8043003c0188553004242b403f80688043027c010804f06490086007809f0c1e00c42a9801f279630f409c805f081e1f3c11e88e3002e008430080590d26048c3d7835516fd0086007806300420b943d4830d0401018e000800f0bf2194c2d680c5029e080202fc001001e00c49e58139013e183c30a8553003e30f40518403018216e4044927f00be32b403180a98a9219ec019405f80be37da044c553027230f4007823d11c628a46568251027e1ebc04480328147003c9e581390aa630f411e88e3040a01645bf8cad16b21a4c09187af06a9027e00080c90062154c00f8aa92766037203fc001001e01fa049c00f04090226007861b11c608f49f44063825a03ca018c001001e026c00f93cb00620f2498590ad07a2103c00b82050182368c0c48063015208f44718a2901121a8430a86e7076e08340ab8cec811353d42dc922726ee2942031c0010136003c6d1818900c653d43078069847a238c1178a2880c7000430a81588063007c2ab809b11c9007e000801f08b615342a8806900c6103c3e78825002e013ca209403045e060c044924b001e08f44718031169e2c5c3814089800241c497b84cf0759018e22d854d00c60064025802480c70004007845b0aa201a49d8854d003e4f2c61e8089009e123424a83cd0806024c07b80fd032a41c4102809b0002003c2a68195030e06640608551013e0cfc0318e3920560e44471820c813f0004174902b04be0af2031c09b0a9a06540c38551067e40ac1c888e301f2083403140938aa24ec404981c71bed024e0078001033203045778f8117da40ac00a80c90a3a02fa044c00f0aa201a49d8854d279608bc0c18df7040a1762034c00f0a9a4f2c61e83c925da42b42078183045e08141808a2680c733ec0078eaf1c724444676405f947628f42e18a3880b32cec5a9807515f900c6007835127ae0d4a015c00f04790086007853680270e1c03985bf03d20fdc007c0010062022461e812b00c6026c0008093024e004c22d806900be022422c90350056107410b81ed0b7600c406b8139210a10d4007809d09f6060402c82fb046650848b88f6301de0cec142813700423b8a049c0010026049c03490350056421402f803103da022461e8ee51d5e439c77540698062035c007809d0306018e000800f0062057406b8089187a04ac087405f8002026c00981271552003c018815d01ae11641f6845b03da02740448c3d027204ac506818309f6060484290351442047421a856f144645743be8dd88057000409382170026116422d81ed27b600aa018c09b0002004c093809f035a024c0f6800f011230f46b08dfb1b9e01a4018831900be370c6fb80631bb5027e00080930026049c0f680891bea37ec6e780d91552370c0668106812700040098127012640d40f68df51bf6183408940938002022461e800f0026049c22c83ed08b614d40f68dfb1be6055c14984c322ba370c0a2849280d3055c007405d8002026c974902f24ca23841bb817a8027004c09340598002095c55480891f0e04f2009c05900ba4ecc0098ead0002003c6fc8089187a0174554803902ae027c3ed8ee30c0e391c76e90110cee3baa02ed3b31552037c034401380b237e49d98b811bb600040448c3d001e4834222805b0c0a2aa401c81570226027c3ed885b25ea49ec26180131b363b6476883051b8501660078df9014601648428e790002003c02c9085017237e402e8e6703224994470824303163a04261860501d901760008089187a003c91687db00b237e426192f51d02096c0829011012501660078df901a2016405c8e791d0600040078089187a00e49a987e11ea6416202cc001001e022461e8ab700b206449ed8ee50cca3b8a02cc001001e022461e805d02923abc02c94ee81a337e400780a301a240d40c78e7a81a300040078089187a00e47418157013e1f6c3f08869101e40d473d80d10bc23a046e1825b020a0b6c07041138002022461e800f0072167a082c001042e096c0c880c3231601a4089813d0616197a076c001011230f40078039044e4d4c3f187db0f8e)))) (q (q (ReplayFast.packedGroup 6 0x154c04a84548017049c011800b00c240d422c80fb00aa01e2005c00b0046087c093800f004e3a0c0008745058215bc9258e12804f002c0118eeb016a37da011d085024d002e3208127001e00043a2800b0046009c2a9845507da032c0188045259205f4109848b02f6440435285610afe12a40368f888063049c0078d5a804f087c0058127001e00043a280271dbe03e40438d86804f008c01c860d0b3d008e3208027024d002e320821f024e00fc0b380a50fc61f7c3f087c70596203c79f800b0046009e03080bf028a40d403481a08047049c095807722b60fb422e853504fa06fa000c12701ee009c00080ef0321000622d811901aa05cc0768023001e03dc30d84d50dde000422c811d004203440a2803101f60154a51809702da299204bc0971bed00c60558ac515922b1c53286af0062109a08cc023056a1164035c00f00d5035601380f70aa604643db837301aa0384930411981ee008c013800f023101b615a84b300da1a3a08cc17701c21b1408c40238046009c07b84590be205da013c0f71ef240d484280ed02e6050c0748043004d050e0388459001e04740a0816b1eae010c0a140efa3120784109818081b711642fb8272800303bc601837f06fa00043b5810f0c1e056406d924a8283003c22c8021023a300c0688adb01221bba04ac3ed012903de093845b02b613b40ac873901ee058c31981411e7a0acc158803a82b715340934141816e008c39c8f470ab2003c22c806900d704740ba40238046065a018c6f317a9008e0939085081200c422d854d033201ac39f84ed09ee056c0b186330bf6018c00f802318b101ae05a854d01da0004601817315862b243248eea806300c40938409016a3c4c2de806b01a100c63088127006203da09cc14f0ddd04960ae80e48173057405c40dd80e232ea055c06301b9012e0938df9013e04940b280ab08b20fb407490851be61fdc0258d60815706140a0948f015605fc09c4141830a3de46fc800f0282010c049809f22fa284453794e30a850616007804b028200940c2809f22fa024c0c48543272a29ba0c4c043142104e608480df1eba523c09c809e830b01840b5d48f017e051408d81a082cb003c6e74143813e0e1c50c4139a2fa024c52e4109813e08846fc408980c204240444135843e32ea099c5e90125046e15a811b022a0624046411f85be042a048c2b3056203ca047c06101a101ce0308047017e034404885d7011d017607d805c80a301cc02840dd80e6037206cc07301b1024e0398092811f023c61e4091812230f2046c08d1879044e0998c3c821304d461e40fd882a30f2023c047187901860308c3c813705bc04d405580aa0702077c77901dd020e0b78082816302c404f406f82ca01ba00dc01b0309012e025812680fb01f404f4045808a049a07cc867024d03d627883be81d7419404f40cd819a409a047c061011d02460308090811b018404640e9a7d630f2036c06d07d5030e08f800f1d0102e616e80e4805305ac0c9816701f1006e014801a815b146c29181090185026e91687e11ea61f6c07482d12759012602480fc80cf003c0934049801e019a022c17d0e7a0782018c43308c2116c0ad8636803f05640cf40198c2a0cda009c12d0a61003e04f8013001e32ea009caa9272e30f48be8093003e0eec00c80ad217e4ecc0eb8459078e02e45348a6b00260bec94283450272298450882c5055a0c72009c0ad0032037a007caa9001e4e5c018400f813e2aa46fb8049003e19ec00786d1091237e42c18112801f0114024809d0136003c3a291891ac203d46fa400fa72e007c0078139187a03ac076814300262a0a075c55301d5050e0b980ed160d03ae39c91a0813719ec6fc404581360124248801f008a160c2c58ec92246044a022c04915524e5c7e783ed2816011461e40cf8046033c0ba404582ae087c0a1805b0089026e024801f281603ac07b85630136124455481d72332462425840eb899203aa04dc4912816007c0b19189033101266f99397187a05bc04d801f0092003c04e819b03de04e40c18afa8337007c2c19397187a50241d08473033600746fa409b955237dc9cb8c3d0072376c82787d30fba48ac6f940499bf22aa4045400f801e0122022c00f008900069b980008077003c01d80008103003c040800080f3003c03c80008037006c000407b813601ea0cfc00f045200020cdc09b03590156000809b00a900a604d8028833312dc000419581360bfa0c9c00f054d064604d835a831b003ca3941898136003c1d94185813610d20bdc09b077105de007862482eb149c00040b5816a00020b9c00f0b4105c604d84b882db003c81b416b801e2f2a0b4c00f1941058e04d841e82c3003c5c2415d974200020adc09b076d05661d6800082ab46d4000414d801e38e20a4c00f2711045e08b8000828f40bc00041459b46000209fc00f289104f60cc8000826f3054000412da3160002091d2e9000104868c78000823b50e4000411381360da2087cf5f0001042604d8364820f003c9a4410581360d7a062c0c5000101ae035800080cf003c03340fd801e386a07cc00f1ae503de04d833881e7003c13140f184ba0002076c00f074d039600783a881c3003c11c40df801e08ea06ec00f04110366007820080c301840004035813600d2061c0c3000102fe05f800081a3) (ReplayFast.packedGroup 6 0x116c53a87a90d764e0c53b87cd0de623a40a54009802a008c17d800501ae16fc0048033007a00744c1803b002d00f60118009005600a404f80050706009e14d83450df2069c0d881ff004e044201dc00d20220e0c22c809f04e61b941da8069021604440d5808103fd007600e809e801300542df802305f6003400280d700c60364372829b05c600f44c18a15036e06ac004803b149100f6011806301b20b8c002829b05f6003406b8a1f036e06ac0048a57007715440a74033813e00149428024805709ec04f4029a7de027a012c10900564fba011c00500b200140068061017e011c08d901102e9007613e8a60802f027c13e8a728023020c31193ac801b00546fe400995ca2a7c00a89830b7e024a002c001002200140078499008635840f78cbb02ce00240c18b02801300040b28011001a32ec0028d61229e008c2a88009001e0e0c0a4847b070e395c752840900aa048c0a384ab095e16bc3ba400d802232ec0b2800d1ac24aa46fa400d82ca002400880050002003c6cb914f1d4a01442048055026d00260088cbb002e0024000800f1cf100260008005007237dc05e801700920e141c3838d001e00440af922b0fbe0b2c3fa85431afe01dc004805701c600cc00640179bee0044002801707fe00743fb8c9e803b000465e4017800a027c01e8017036206a403e401783de02c2008c09f070e005a002c061004a0074000802500c202fc0c58023001e00ec30d845908b60fb407d8535005200fc1cb8149070e0044022915d0ade4f7c0028ed524961cec72b4045800200540a4838500824d1c3ed88691cf635fc73384bd01064eb423b847d08861bd428b814b0c12237a020c0011cf10046000839702de004201fccbb000211641f68029001e12643e2815f030628d2014c00108b20fb401f827b005201249e880a6807f0004007827b029100ee0848001030608bc0158a2880631cdc36b40258002008c0078383004a154409e8183045e026424c813b146a0b8c37c8148804700540a68387004602740188061017e062c6b08001002a02a2018c0150062053401d91a90fbe1fd4165816f00820e141c3838d1ac211ec095803f001a09dc8f2403f802a05348d487df0fea0b2c0b7804108f63f64095800d01ce002406386bf00ee0a540f28f32807700540008e06806300540078e828047005c65d401d81d205aa00dd22d0fbe215400e803908ea026c001401780e2012a00ac779002a042400b821b24c2027c011809f024e005c1c78779008a006a011c15d00be02e407982708043087c04f4017802e005409a809e802f000400a8109020a086c3bc8f5d015e01c400b80230b8a0bec0689115039d006e56387970efa2b2200ac0010076049c3bc804f002a0174010801b006204143a586c3039100c609380210ef2006c04f8c0308b23ddc018827d0f2e29d2010c001024e1de4098401580760384027803b0042005404f838f0063049c3bc8ac70efa006c5644015800200c4093800f0ef20d2c1a3803f1ffe3cf4081801505663dd407a801f016500fe3bc8021007e072202cc0fd00e50086018802100021de42ab853d00b23ffc8928f3d06960ad400a817480431de40104031806200041178001024e003c24c8a31146a0e3c0a4405980b22b24563877f157d016602c8af90f322ba202cc7810f1a2b9a027c03b024e1de4076812506820b84022805900021de42ab804e80bb08dc025405980021de4093803b008a049417080ed0682041c5c68059004a08ba02cc7790076041c09380ed0682049417082df008a2e340ae816100be4a1400a8059010a055c00085471979016605f851d003e00aa01fc03f005500ee02c803b151d01660938779008b008400dc01b015a116a01fc01b015a070201dc77d0f061e2c5468a8b26f629fa018c0010305008e1a180ec800300c4093803f02a600dc011805d007605fc0be8cbb0ff61f7c165800127b60162000c09f0cfe0002019c6c11055000604f8037006200fc0a9803b02fe32ec3fd87e1101e1f7c165817d00ba008c09380010066011425f85411d563b6c20493068077000404f803b004603b40b9819c80bb37dc0118031013e00dc00083ff00ba47b43428ee880bb00ec65d40599eae12fc75740558b4e051a022cd9d01923ba201fc03f008a00c408b810b05c6047c04f800102124fbc53f403f808a00c40218f79007d0116022805900aa28a40188127036206cc53f8a8502ba154c05c80e514ba0b8416a80bd151604bc53d4059942601560008108808b00ec01fc001005500ee000804a806f019c6e74031824e03a403080bf0002012c22d854d0aa6017401b80a3006100de22d808f0a9a154c03d805d00c202fc00780010212012c01d8c1302ea053c0b486ef039200dc0158a868077116c2a6855300c202fc047800100964cf4018c02b0002042454481391516171c6fb4027822a042a005c04701190006005800105f60372005c1970016009c04f8779024e00043a29035004200c4307924b016a2b6c32c813322fa0a8a018c00b007e049c81a8027013e00043a28069006201140ae803a808b01a43bc90350042300c06d91251eee024409f834f021605f402c403f824e40d414381548063049c81a806a804f1de409380010e8a03a4047903508b203ec0a0805500be0632005c12700021d140058049029a)) (q (ReplayFast.packedGroup 5 0x4c01ac5ad01e2197a014c00f0ec6008c00c80090e261cac27384cf08e60334069849702424932011c6e52935004e3b1800f003200a43db81df072a0e6c3718013057a008c06986aa806700bc00e83b1000e186c0258cbb0012110c25e802c803f008400f802f013e001c00480331976403c3ed8037075e0fcc01a4033997600bc04f8007201e1f6c0048033006f030c00e804d003500ce04f8007045a00241d787c51d8e11d40198035805e027c003900f0fb60024756939d1d4d00ce004803301363b72019c09f0cd2001a017c09f00ca00ae0458006803f001c30d804a800f37e40038cbb00e2027c00f80b70a6a40c46fa401f80e20bec0ca802101da0bbc00f402985da049a013c0671c910096074812680030004198402380ce0004a144021a022049a002c0050379007e0028aaa803b019c733401b80ce39ea00bc45d024d005600080c0801f1544093400b80ce0102003c009002a37f4093800f0016027c9ff87df10aa008400380bd1bee079c0f281e30fc2203c3f283af0072005c1e1930f08ea006c2048dda8037049c00280150ade05bc22a81f50c022f1c0de87b50f5e1ea40868bfb17f20dac26b855f106e21b445d864d02f1005e093800507da01d40fa8bc6800f0014093809f27fe1f7c00387e3105209fc12187e1101e0b2c00b818b018a014c7f883ed25f2063c7534017800a049c0b781bd03ea0fb42894007824e001c002809f27fe1f8c414827f0486043c0c583ff0a25003e00a8067000a37e4005809f1cce3a0c0b7922d0fc61f84414880f00ca37dc05e821f04fe19bc12180c3021e05440c591dd1cf5002e00a809f00b600e404e8df9001248b43ed87df10b60b2c42a80eb006e0fcc25f80bb0006431c094856f0d7a006c78e8889113615e42ae93331bf601fc6fe4009800237ca002c127000a0034004801700b2003c0258005001a005c0238061001600d480880ce801700bc0028017008e002400e800b0046007c07f4023800200240c3401fa292451a00ec0470039003e0008061008e023c0079011019e05ac01a81d9003e061c080801d8226022200bc009013e0e1c00e80170126078c00793db0046012c0848cbb1c92028472840238002018c0f1807108b232ec1f685f500723d1c0cf80531fe21f4c3ee8ab4802f002404f8387002d0076004809f070e00ac014801781be01c4070400980460024049809f000a0e0c0158029002e009c00e4017802a008c00480930706027c139917d05f6003400280d7001e009400b89830b8e071c53883710999009601180090126027c0029285004a008c04f800922fa024c1c682fb001a001406b861b0e76) (q (ReplayFast.packedGroup 3 0x1c05b8535001600240b793ff000b3e9c002400b8016001c05b853502de0014560880c800f062c05f800380c2000600680010056027a000c0070c36012c65d80130002027c003900f0fbe215401c800f000637d404f8007201e1f6c11680110011003e0178dda8003001c30d804b1976027c116800f01be0002007c01f0ec600d400780190026027c003861b009632ec80787df10aa08b40048023025a005c29783ed08664c3c46491d902e211cc9ef856f0bd60a740184013800e186c00f804b197600240b7802f013e403c3f08f530fb63c8c3f187c7045a00741d8803300361d8c261802d00de543401382eb0052) (ReplayFast.packedGroup 1 0x3001a0004012802102d632ec0048015000e002402480b70a6a05bc00291a88013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32457 : (runProg 6 (evenMask 217) (s32457,get4 s32457 0) p32457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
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
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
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
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h18 h21 h38 h44 h56 h72 h77 h80 h82 h85 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6373 u18 18) u44 44) u82 82) u108 108)
  have u89 := (R (R (R (R Z6374 u18 18) u44 44) u82 82) u108 108)
  have u59 := (R (R (R (R Z6375 u18 18) u44 44) u82 82) u108 108)
  have u123 := (R (R (R (R Z6376 u18 18) u44 44) u82 82) u108 108)
  have u13 := (R (R (R (R (R Z7313 u18 18) u44 44) u77 77) u82 82) u108 108)
  have u16 := (R (R (R (R (R Z7404 u18 18) u44 44) u80 80) u82 82) u108 108)
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s32457 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3443,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1036 u82 82),Z4704,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1837,Z5744,Z1837,Z1837⟩,⟨(R Z2699 u120 120),(R (R Z7553 u18 18) u82 82),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z175,Z3715,Z175,Z175⟩,⟨Z1228,(R (R Z4803 u8 8) u72 72),Z1228,Z1228⟩,⟨(R Z2139 u44 44),Z6871,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u56 Z2875 56),(R (R Z7752 u44 44) u108 108),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z507,(R (R Z3988 u8 8) u72 72),Z507,Z507⟩,⟨Z1503,Z4910,Z1503,Z1503⟩,⟨(R Z2377 u102 102),Z7044,(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4312,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1603,Z5154,Z1603,Z1603⟩,⟨Z2570,Z7251,Z2570,Z2570⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3524,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1099 21),(R (R Z4749 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1870 u108 108),Z6738,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2757 56),Z7648,(R u56 Z2757 56),(R u56 Z2757 56)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3763,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R Z4832 u8 8) u72 72),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R Z2169 u108 108),Z6905,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z2932 121),Z7773,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4024 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1519,Z5003,Z1519,Z1519⟩,⟨Z2415,Z7108,Z2415,Z2415⟩,Z3181⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4420,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R Z1653 u80 80),Z5192,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2616 u59 59),(R (R Z7277 u44 44) u108 108),(R Z2616 u59 59),(R Z2616 u59 59)⟩,(R u56 Z3284 56)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3599,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1146 u82 82) u85 85),(R (R Z4767 u8 8) u72 72),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u37 Z1962 37),(R (R Z6801 u18 18) u82 82),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2806,Z7678,Z2806,Z2806⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3830,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u27 Z1395 27),(R (R Z4853 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2284 37),(R (R Z6957 u18 18) u82 82),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2956 57),(R (R Z7799 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4116,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1541,Z5077,Z1541,Z1541⟩,⟨(R u16 Z2445 16),Z7140,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3202⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4512,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1734 u38 38),Z5377,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u56 Z2648 56),(R (R Z7513 u18 18) u82 82),(R u56 Z2648 56),(R u56 Z2648 56)⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3651,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1195 u85 85),(R (R Z4786 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u57 Z2070 57),Z6844,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2858 u103 103),(R (R Z7717 u44 44) u108 108),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z478,Z3874,Z478,Z478⟩,⟨(R u91 Z1427 91),(R (R Z4881 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2350 u38 38),Z7013,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R (R Z3076 u44 44) u59 59),(R (R Z7827 u44 44) u108 108),(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩,⟨⟨(R u13 Z679 13),Z4206,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u27 Z1564 27),Z5101,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2516 121),(R (R (R (R Z7208 u18 18) u44 44) u82 82) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3241⟩,⟨⟨(R u91 Z982 91),Z4612,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1801,Z5479,Z1801,Z1801⟩,⟨(R u56 Z2666 56),(R (R Z7536 u18 18) u82 82),(R u56 Z2666 56),(R u56 Z2666 56)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3449,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1040,Z4728,Z1040,Z1040⟩,⟨Z1850,Z5776,Z1850,Z1850⟩,⟨(R u37 Z2712 37),(R (R Z7558 u18 18) u82 82),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z183,Z3721,Z183,Z183⟩,⟨(R Z1249 u120 120),(R (R Z4808 u8 8) u72 72),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2148,Z6875,Z2148,Z2148⟩,⟨(R u56 Z2879 56),Z7758,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z511,(R (R Z3996 u8 8) u72 72),Z511,Z511⟩,⟨Z1507,Z4946,Z1507,Z1507⟩,⟨Z2382,(R (R Z7083 u18 18) u82 82),Z2382,Z2382⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z723 u80 80),Z4344,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1621,Z5165,Z1621,Z1621⟩,⟨Z2581,Z7257,Z2581,Z2581⟩,(R u56 Z3272 56)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3550,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1109,(R (R Z4753 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u37 Z1883 37),(R (R Z6750 u18 18) u82 82),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u56 Z2768 56),(R (R Z7653 u44 44) u108 108),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R Z294 u72 72),Z3780,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u27 Z1364 27),(R (R Z4837 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R Z2194 u44 44) u59 59),Z6911,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u121 Z2942 121),(R (R Z7778 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4038 u8 8) u72 72),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1527,Z5048,Z1527,Z1527⟩,⟨Z2427,(R (R Z7121 u44 44) u108 108),Z2427,Z2427⟩,Z3187⟩,⟨⟨(R u16 Z781 16),Z4434,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R Z1657 u80 80),Z5262,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2624,Z7286,Z2624,Z2624⟩,Z3296⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1158,(R (R Z4771 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u37 Z1972 37),(R (R Z6805 u18 18) u82 82),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2811 56),(R (R Z7690 u44 44) u108 108),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z3840,(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R u27 Z1399 27),(R (R Z4858 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2304 101),Z6979,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2976 121),Z7810,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u13 (R Z639 u5 5) 13),Z4132,(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨Z1545,Z5087,Z1545,Z1545⟩,⟨(R u16 Z2455 16),(R (R Z7154 u44 44) u108 108),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3206⟩,⟨⟨Z936,Z4526,Z936,Z936⟩,⟨(R Z1759 u102 102),Z5409,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u56 Z2653 56),(R (R Z7520 u18 18) u82 82),(R u56 Z2653 56),(R u56 Z2653 56)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3666,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1199,(R (R Z4790 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u121 Z2100 121),(R (R Z6849 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 Z2863 56),Z7736,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z486,Z3879,Z486,Z486⟩,⟨Z1446,(R (R Z4888 u8 8) u72 72),Z1446,Z1446⟩,⟨(R Z2355 u38 38),(R (R Z7019 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3100 u123 123),(R (R Z7831 u44 44) u108 108),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨(R u16 Z683 16),Z4242,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u27 Z1571 27),Z5116,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2529 121),(R (R Z7212 u18 18) u82 82),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3251⟩,⟨⟨Z1008,Z4644,Z1008,Z1008⟩,⟨(R Z1814 u103 103),Z5500,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2677,(R (R Z7541 u18 18) u82 82),Z2677,Z2677⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3475,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1051 21),(R (R Z4735 u8 8) u72 72),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1857,Z5855,Z1857,Z1857⟩,⟨(R u101 Z2732 101),(R (R Z7565 u18 18) u82 82),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z190 u72 72),Z3746,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z4813 u8 8) u72 72),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2161,Z6880,Z2161,Z2161⟩,⟨(R u56 Z2885 56),Z7763,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4004 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1511,Z4953,Z1511,Z1511⟩,⟨Z2401,(R (R Z7087 u18 18) u82 82),Z2401,Z2401⟩,Z3155⟩,⟨⟨(R u16 Z729 16),Z4364,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1628,Z5178,Z1628,Z1628⟩,⟨(R Z2590 u82 82),Z7263,(R Z2590 u82 82),(R Z2590 u82 82)⟩,Z3276⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3568,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1135,(R (R Z4757 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u101 Z1899 101),Z6762,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2786,(R (R Z7668 u44 44) u108 108),Z2786,Z2786⟩⟩,⟨⟨Z300,Z3787,Z300,Z300⟩,⟨(R u91 Z1379 91),(R (R Z4844 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z6947 u18 18) u82 82),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u57 Z2948 57),Z7788,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4046 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1533,Z5057,Z1533,Z1533⟩,⟨(R Z2433 u103 103),(R (R Z7130 u44 44) u108 108),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3194⟩,⟨⟨(R u16 Z789 16),Z4464,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5341,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2632,(R (R Z7503 u18 18) u82 82),Z2632,Z2632⟩,Z3303⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3632,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1173,(R (R Z4776 u8 8) u72 72),Z1173,Z1173⟩,⟨(R u56 Z2028 56),(R (R Z6832 u44 44) u108 108),(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨Z2824,(R (R Z7698 u44 44) u108 108),Z2824,Z2824⟩⟩,⟨⟨(R u65 Z441 65),Z3860,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1403 27),(R (R Z4866 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2316 101),Z6990,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2980 121),(R (R Z7819 u44 44) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u13 (R Z644 u5 5) 13),Z4146,(R u13 (R Z644 u5 5) 13),(R u13 (R Z644 u5 5) 13)⟩,⟨Z1550,Z5091,Z1550,Z1550⟩,⟨Z2469,Z7160,Z2469,Z2469⟩,Z3210⟩,⟨⟨(R u91 Z964 91),Z4542,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1763 u102 102),Z5432,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u56 Z2658 56),(R (R Z7525 u18 18) u82 82),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3690,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u56 Z1205 56),(R (R Z4794 u8 8) u72 72),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2112,Z6859,Z2112,Z2112⟩,⟨(R u56 Z2867 56),Z7742,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z495,Z3883,Z495,Z495⟩,⟨(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R Z4895 u8 8) u72 72),(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R (R Z1494 u77 77) u85 85) u89 89)⟩,⟨Z2361,Z7025,Z2361,Z2361⟩,⟨Z3105,Z7838,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z687 16),Z4264,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u91 Z1585 91),Z5129,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2547,(R (R Z7231 u44 44) u108 108),Z2547,Z2547⟩,(R Z3259 u123 123)⟩,⟨⟨(R Z1015 u18 18),Z4668,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1821,Z5606,Z1821,Z1821⟩,⟨Z2687,(R (R Z7545 u18 18) u82 82),Z2687,Z2687⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3512,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4740 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z1866 u108 108),Z6725,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2748 u85 85),Z7643,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3754,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1331 u18 18) u25 25),(R (R Z4826 u8 8) u72 72),(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨(R Z2165 u108 108),(R (R Z6894 u44 44) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u57 Z2923 57),Z7767,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4014 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1515,Z4980,Z1515,Z1515⟩,⟨Z2409,(R (R Z7091 u18 18) u82 82),Z2409,Z2409⟩,Z3174⟩,⟨⟨Z768,Z4388,Z768,Z768⟩,⟨Z1643,Z5184,Z1643,Z1643⟩,⟨Z2594,(R (R Z7273 u44 44) u108 108),Z2594,Z2594⟩,Z3280⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1142 u82 82) u85 85),(R (R Z4762 u8 8) u72 72),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z6797 u18 18) u82 82),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7672 u44 44) u108 108),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3823,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1388 91),(R (R Z4849 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2222 u123 123),(R (R Z6951 u18 18) u82 82),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u57 Z2952 57),Z7792,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4060,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1537,Z5072,Z1537,Z1537⟩,⟨Z2438,Z7135,Z2438,Z2438⟩,Z3198⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4480,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5363,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2644 u123 123),(R (R Z7507 u18 18) u82 82),(R Z2644 u123 123),(R Z2644 u123 123)⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1183,(R (R Z4782 u8 8) u72 72),Z1183,Z1183⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),Z6836,(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z7713 u44 44) u108 108),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z463,Z3864,Z463,Z463⟩,⟨(R u91 Z1423 91),(R (R Z4873 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2341,Z6997,Z2341,Z2341⟩,⟨Z3052,(R (R Z7823 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨(R u16 (R u13 Z674 13) 16),Z4164,(R u16 (R u13 Z674 13) 16),(R u16 (R u13 Z674 13) 16)⟩,⟨(R u27 Z1554 27),Z5096,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7203 u18 18) u82 82),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,(R Z3234 u59 59)⟩,⟨⟨(R u91 Z973 91),Z4552,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1788,Z5462,Z1788,Z1788⟩,⟨Z2662,(R (R Z7530 u18 18) u82 82),Z2662,Z2662⟩,Z3359⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3707,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u56 Z1214 56),(R (R Z4799 u8 8) u72 72),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2134,(R (R Z6866 u44 44) u108 108),Z2134,Z2134⟩,⟨(R u56 Z2871 56),(R (R Z7748 u44 44) u108 108),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z499,(R (R Z3978 u8 8) u72 72),Z499,Z499⟩,⟨(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R Z4903 u8 8) u72 72),(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R (R Z1499 u77 77) u85 85) u89 89)⟩,⟨Z2368,Z7032,Z2368,Z2368⟩,⟨(R u57 Z3116 57),Z7845,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z714,Z4292,Z714,Z714⟩,⟨(R u91 Z1592 91),Z5137,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2563 u18 18),(R (R Z7241 u44 44) u108 108),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3264⟩,⟨⟨Z1032,Z4684,Z1032,Z1032⟩,⟨Z1828,Z5715,Z1828,Z1828⟩,⟨(R Z2694 u120 120),(R (R (R (R Z7549 u18 18) u44 44) u82 82) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1037 u82 82),Z4708,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1845,Z5750,Z1845,Z1845⟩,⟨Z2700,(R (R Z7554 u18 18) u82 82),Z2700,Z2700⟩⟩,⟨⟨Z176,Z3716,Z176,Z176⟩,⟨Z1229,(R (R Z4804 u8 8) u72 72),Z1229,Z1229⟩,⟨(R Z2140 u44 44),Z6872,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u56 Z2876 56),(R (R Z7753 u44 44) u108 108),(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z508,(R (R Z3990 u8 8) u72 72),Z508,Z508⟩,⟨Z1504,Z4912,Z1504,Z1504⟩,⟨(R Z2379 u102 102),(R (R Z7046 u44 44) u108 108),(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4314,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1606,Z5159,Z1606,Z1606⟩,⟨Z2573,Z7254,Z2573,Z2573⟩,(R u56 Z3269 56)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3525,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1103 21),(R (R Z4750 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1879 37),(R (R Z6741 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2758,Z7649,Z2758,Z2758⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3775,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1356 u89 89),(R (R Z4833 u8 8) u72 72),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2170,Z6906,Z2170,Z2170⟩,⟨(R u121 Z2933 121),Z7774,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4028 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1520,Z5010,Z1520,Z1520⟩,⟨Z2418,Z7110,Z2418,Z2418⟩,Z3182⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4424,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1654,Z5241,Z1654,Z1654⟩,⟨(R Z2619 u59 59),Z7279,(R Z2619 u59 59),(R Z2619 u59 59)⟩,Z3291⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3603,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1148,(R (R Z4768 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u37 Z1969 37),(R (R Z6802 u18 18) u82 82),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2807 56),Z7680,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3833,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u27 Z1396 27),(R (R Z4854 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 (R u13 Z2285 13) 37),(R (R Z6958 u18 18) u82 82),(R u37 (R u13 Z2285 13) 37),(R u37 (R u13 Z2285 13) 37)⟩,⟨(R u121 Z2973 121),(R (R Z7800 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u13 Z621 13),Z4122,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨Z1542,Z5083,Z1542,Z1542⟩,⟨Z2449,(R (R Z7145 u44 44) u108 108),Z2449,Z2449⟩,Z3203⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4516,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1735 u38 38),Z5379,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2649,(R (R (R (R Z7515 u18 18) u44 44) u82 82) u108 108),Z2649,Z2649⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3661,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1196 u85 85),(R (R Z4787 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u57 Z2076 57),Z6845,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u56 Z2860 56),Z7719,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z480,Z3875,Z480,Z480⟩,⟨(R u91 Z1428 91),(R (R Z4882 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2351 u38 38),(R (R Z7016 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3089,(R (R Z7828 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R u13 Z680 13),Z4210,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u27 Z1565 27),Z5112,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2519 121),(R (R Z7209 u18 18) u82 82),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3245⟩,⟨⟨Z989,Z4616,Z989,Z989⟩,⟨Z1811,Z5492,Z1811,Z1811⟩,⟨Z2667,(R (R Z7538 u18 18) u82 82),Z2667,Z2667⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3469,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1041 u82 82),Z4732,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1851,Z5780,Z1851,Z1851⟩,⟨(R u37 Z2714 37),(R (R Z7561 u18 18) u82 82),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z187,Z3722,Z187,Z187⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z4810 u8 8) u72 72),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2150,Z6877,Z2150,Z2150⟩,⟨(R u56 Z2880 56),Z7759,(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨Z512,(R (R Z3998 u8 8) u72 72),Z512,Z512⟩,⟨Z1508,Z4947,Z1508,Z1508⟩,⟨Z2388,(R (R Z7084 u18 18) u82 82),Z2388,Z2388⟩,(R u121 Z3144 121)⟩,⟨⟨Z724,Z4348,Z724,Z724⟩,⟨(R u16 Z1622 16),Z5171,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2584,(R (R Z7258 u44 44) u108 108),Z2584,Z2584⟩,(R u56 Z3273 56)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3563,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1110,(R (R Z4754 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u37 Z1885 37),Z6753,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2771,(R (R Z7660 u44 44) u108 108),Z2771,Z2771⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3783,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u27 Z1371 27),(R (R Z4838 u8 8) u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2207,Z6912,Z2207,Z2207⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7779 u44 44) u108 108),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4040 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1528,Z5054,Z1528,Z1528⟩,⟨(R Z2429 u103 103),Z7122,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3188⟩,⟨⟨(R u16 Z783 16),Z4444,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1658 u80 80),Z5301,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2626,Z7290,Z2626,Z2626⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1163 21),(R (R Z4772 u8 8) u72 72),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z1973 37),(R (R Z6822 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2813 56),Z7691,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z3854,(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨(R u27 Z1400 27),(R (R Z4862 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2307 101),(R (R Z6985 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2977 121),Z7812,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u13 (R Z640 u5 5) 13),Z4138,(R u13 (R Z640 u5 5) 13),(R u13 (R Z640 u5 5) 13)⟩,⟨Z1546,Z5088,Z1546,Z1546⟩,⟨(R Z2456 u44 44),(R (R Z7155 u44 44) u108 108),(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3207⟩,⟨⟨(R u27 Z941 27),Z4528,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1760 u102 102),Z5410,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u56 Z2654 56),(R (R Z7522 u18 18) u82 82),(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1200 u85 85),(R (R Z4791 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2102 121),Z6852,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2864 56),Z7737,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z488,Z3880,Z488,Z488⟩,⟨Z1447,(R (R Z4891 u8 8) u72 72),Z1447,Z1447⟩,⟨Z2356,(R (R Z7020 u44 44) u108 108),Z2356,Z2356⟩,⟨(R (R Z3101 u108 108) u123 123),(R (R Z7832 u44 44) u108 108),(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨(R u16 Z684 16),Z4246,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u27 Z1572 27),Z5125,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2532 121),(R (R Z7213 u18 18) u82 82),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3252⟩,⟨⟨(R Z1011 u18 18),Z4652,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R Z1817 u103 103),Z5587,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2681,(R (R Z7542 u18 18) u82 82),Z2681,Z2681⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3508,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4736 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1860,Z5856,Z1860,Z1860⟩,⟨(R u101 Z2734 101),(R (R Z7566 u18 18) u82 82),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z191,Z3749,Z191,Z191⟩,⟨(R (R Z1328 u18 18) u25 25),(R (R Z4814 u8 8) u72 72),(R (R Z1328 u18 18) u25 25),(R (R Z1328 u18 18) u25 25)⟩,⟨Z2162,Z6881,Z2162,Z2162⟩,⟨(R u57 Z2915 57),Z7764,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4006 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1512,Z4960,Z1512,Z1512⟩,⟨Z2403,(R (R (R (R Z7088 u18 18) u44 44) u82 82) u108 108),Z2403,Z2403⟩,Z3158⟩,⟨⟨(R u16 Z733 16),Z4368,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1634,Z5180,Z1634,Z1634⟩,⟨(R Z2591 u82 82),(R (R Z7265 u44 44) u108 108),(R Z2591 u82 82),(R Z2591 u82 82)⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3569,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1136,(R (R Z4758 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u101 Z1901 101),(R (R Z6794 u18 18) u82 82),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2788,(R (R Z7669 u44 44) u108 108),Z2788,Z2788⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3789,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1380 91),(R (R Z4846 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z6948 u18 18) u82 82),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u57 Z2949 57),Z7789,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z593,(R (R Z4048 u8 8) u72 72),Z593,Z593⟩,⟨Z1534,Z5061,Z1534,Z1534⟩,⟨(R Z2434 u103 103),Z7132,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3195⟩,⟨⟨(R u16 Z790 16),Z4468,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5352,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2639,(R (R Z7504 u18 18) u82 82),Z2639,Z2639⟩,Z3306⟩⟩,⟨⟨⟨Z88,Z3633,Z88,Z88⟩,⟨Z1180,(R (R Z4777 u8 8) u72 72),Z1180,Z1180⟩,⟨(R (R Z2033 u8 8) u38 38),Z6833,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2845,Z7701,Z2845,Z2845⟩⟩,⟨⟨(R u65 Z447 65),Z3861,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1404 27),(R (R Z4867 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2325 u77 77),Z6993,(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨(R u121 Z2981 121),(R (R Z7820 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z671,Z4148,Z671,Z671⟩,⟨Z1551,Z5092,Z1551,Z1551⟩,⟨Z2475,Z7161,Z2475,Z2475⟩,Z3211⟩,⟨⟨(R u91 Z967 91),Z4544,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1765,Z5441,Z1765,Z1765⟩,⟨(R u56 Z2659 56),(R (R Z7526 u18 18) u82 82),(R u56 Z2659 56),(R u56 Z2659 56)⟩,Z3352⟩⟩,⟨⟨⟨Z141,Z3691,Z141,Z141⟩,⟨(R u56 Z1208 56),(R (R Z4796 u8 8) u72 72),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2117,(R (R Z6863 u44 44) u108 108),Z2117,Z2117⟩,⟨(R u56 Z2868 56),Z7744,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z496,Z3884,Z496,Z496⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z4896 u8 8) u72 72),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2362,Z7029,Z2362,Z2362⟩,⟨(R u57 Z3106 57),Z7839,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z688,Z4268,Z688,Z688⟩,⟨(R u91 Z1586 91),Z5133,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2553,Z7232,Z2553,Z2553⟩,(R Z3260 u123 123)⟩,⟨⟨Z1021,Z4670,Z1021,Z1021⟩,⟨Z1822,Z5661,Z1822,Z1822⟩,⟨Z2688,(R (R (R (R Z7546 u18 18) u44 44) u82 82) u108 108),Z2688,Z2688⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,(R (R Z4741 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1867,Z6728,Z1867,Z1867⟩,⟨Z2753,(R (R Z7645 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3756,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1345,(R (R Z4827 u8 8) u72 72),Z1345,Z1345⟩,⟨(R Z2166 u108 108),Z6897,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2926 57),(R (R Z7769 u44 44) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4016 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1516,Z4985,Z1516,Z1516⟩,⟨Z2411,(R (R Z7092 u18 18) u82 82),Z2411,Z2411⟩,Z3178⟩,⟨⟨Z770,Z4404,Z770,Z770⟩,⟨Z1645,Z5185,Z1645,Z1645⟩,⟨Z2600,(R (R Z7274 u44 44) u108 108),Z2600,Z2600⟩,(R u56 Z3281 56)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1143 u82 82) u85 85),(R (R Z4763 u8 8) u72 72),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u37 Z1959 37),(R (R Z6798 u18 18) u82 82),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7674,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R Z326 u5 5),Z3826,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1390 91),(R (R Z4850 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2276,(R (R (R (R Z6952 u18 18) u44 44) u82 82) u108 108),Z2276,Z2276⟩,⟨(R u57 Z2953 57),Z7794,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4068,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1538,Z5073,Z1538,Z1538⟩,⟨(R u16 Z2439 16),Z7136,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3199⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4488,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1712,Z5367,Z1712,Z1712⟩,⟨(R Z2645 u123 123),(R (R Z7509 u18 18) u82 82),(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3313⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1184,(R (R Z4783 u8 8) u72 72),Z1184,Z1184⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z6839,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7714 u44 44) u108 108),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z471,Z3866,Z471,Z471⟩,⟨(R u91 Z1424 91),(R (R Z4874 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2342,Z6998,Z2342,Z2342⟩,⟨(R (R Z3073 u44 44) u59 59),(R (R Z7824 u44 44) u108 108),(R (R Z3073 u44 44) u59 59),(R (R Z3073 u44 44) u59 59)⟩⟩,⟨⟨(R u16 (R u13 Z675 13) 16),Z4180,(R u16 (R u13 Z675 13) 16),(R u16 (R u13 Z675 13) 16)⟩,⟨(R u27 Z1558 27),Z5097,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7205 u18 18) u82 82),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,(R Z3236 u59 59)⟩,⟨⟨(R u91 Z977 91),Z4584,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1789,Z5467,Z1789,Z1789⟩,⟨Z2663,(R (R (R (R Z7532 u18 18) u44 44) u82 82) u108 108),Z2663,Z2663⟩,Z3372⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3708,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u56 Z1216 56),(R (R Z4800 u8 8) u72 72),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2135,(R (R Z6867 u44 44) u108 108),Z2135,Z2135⟩,⟨(R u56 Z2872 56),(R (R Z7749 u44 44) u108 108),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨Z501,(R (R Z3980 u8 8) u72 72),Z501,Z501⟩,⟨Z1500,Z4905,Z1500,Z1500⟩,⟨Z2371,Z7033,Z2371,Z2371⟩,⟨(R u57 Z3118 57),Z7846,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z715,Z4296,Z715,Z715⟩,⟨(R u91 Z1596 91),Z5139,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2564 u18 18),Z7242,(R Z2564 u18 18),(R Z2564 u18 18)⟩,Z3265⟩,⟨⟨Z1033,Z4688,Z1033,Z1033⟩,⟨Z1830,Z5716,Z1830,Z1830⟩,⟨(R Z2695 u120 120),(R (R (R (R Z7550 u18 18) u44 44) u82 82) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3446,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1038 u82 82),Z4724,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1847,Z5751,Z1847,Z1847⟩,⟨(R u37 Z2703 37),(R (R Z7555 u18 18) u82 82),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z181,Z3718,Z181,Z181⟩,⟨Z1232,(R (R Z4806 u8 8) u72 72),Z1232,Z1232⟩,⟨(R Z2141 u44 44),Z6873,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u56 Z2877 56),Z7755,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z509,(R (R Z3992 u8 8) u72 72),Z509,Z509⟩,⟨Z1505,Z4937,Z1505,Z1505⟩,⟨(R Z2380 u102 102),Z7048,(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4316,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u16 Z1614 16),Z5162,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2578,Z7255,Z2578,Z2578⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3539,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1104 21),(R (R Z4751 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1880 37),Z6743,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2764 56),Z7650,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3776,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R (R Z1357 u82 82) u89 89),(R (R Z4835 u8 8) u72 72),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2181,Z6907,Z2181,Z2181⟩,⟨(R u121 Z2939 121),(R (R Z7776 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z560,(R (R Z4030 u8 8) u72 72),Z560,Z560⟩,⟨Z1521,Z5042,Z1521,Z1521⟩,⟨Z2420,(R (R Z7111 u44 44) u108 108),Z2420,Z2420⟩,Z3184⟩,⟨⟨(R u16 Z778 16),Z4428,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1655 u80 80),Z5248,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2621,Z7284,Z2621,Z2621⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1151 21),(R (R Z4769 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1970 37),(R (R Z6803 u18 18) u82 82),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2808 56),Z7682,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R Z352 u103 103),Z3835,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u27 Z1397 27),(R (R Z4856 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2290 37),(R (R Z6975 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2974 121),(R (R Z7801 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u13 Z628 13),Z4128,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨Z1543,Z5085,Z1543,Z1543⟩,⟨(R u16 Z2450 16),Z7146,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3204⟩,⟨⟨(R u65 Z872 65),Z4520,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1737 u38 38),Z5403,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2651,(R (R Z7516 u18 18) u82 82),Z2651,Z2651⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3663,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1197 u85 85),(R (R Z4788 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2093 121),Z6846,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2861 56),Z7733,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z481,Z3876,Z481,Z481⟩,⟨(R u91 Z1429 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2353 u38 38),(R (R Z7017 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3096,(R (R Z7829 u44 44) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u13 Z681 13),Z4220,(R u13 Z681 13),(R u13 Z681 13)⟩,⟨(R u27 Z1566 27),Z5113,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2523 121),(R (R Z7210 u18 18) u82 82),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3246⟩,⟨⟨Z995,Z4620,Z995,Z995⟩,⟨(R Z1812 u103 103),Z5494,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2675,(R (R (R (R Z7539 u18 18) u44 44) u82 82) u108 108),Z2675,Z2675⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3470,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1044 21),(R (R Z4733 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1854,Z5851,Z1854,Z1854⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7562 u18 18) u82 82),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R Z188 u72 72),Z3742,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4811 u8 8) u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2152,Z6878,Z2152,Z2152⟩,⟨(R u56 Z2881 56),Z7760,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4000 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1509,Z4949,Z1509,Z1509⟩,⟨Z2389,(R (R Z7085 u18 18) u82 82),Z2389,Z2389⟩,(R u121 Z3149 121)⟩,⟨⟨(R u16 (R u13 Z726 13) 16),Z4352,(R u16 (R u13 Z726 13) 16),(R u16 (R u13 Z726 13) 16)⟩,⟨(R u16 Z1623 16),Z5176,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2588,Z7260,Z2588,Z2588⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3564,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1111,(R (R Z4755 u8 8) u72 72),Z1111,Z1111⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6757 u44 44) u108 108),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2778 u38 38),Z7665,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3784,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u27 Z1374 27),(R (R Z4839 u8 8) u72 72),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2209,Z6913,Z2209,Z2209⟩,⟨Z2946,(R (R Z7780 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z579,(R (R Z4042 u8 8) u72 72),Z579,Z579⟩,⟨Z1529,Z5055,Z1529,Z1529⟩,⟨(R Z2430 u103 103),Z7124,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3192⟩,⟨⟨(R u16 Z784 16),Z4452,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1659,Z5315,Z1659,Z1659⟩,⟨Z2627,(R (R Z7501 u18 18) u82 82),Z2627,Z2627⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1164 21),(R (R Z4773 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1974 37),Z6826,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2814 56),Z7693,(R u56 Z2814 56),(R u56 Z2814 56)⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z3858,(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,⟨(R u27 Z1401 27),(R (R Z4863 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2310 101),Z6986,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2978 121),Z7813,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u13 (R Z642 u5 5) 13),Z4140,(R u13 (R Z642 u5 5) 13),(R u13 (R Z642 u5 5) 13)⟩,⟨Z1548,Z5089,Z1548,Z1548⟩,⟨Z2463,(R (R Z7156 u44 44) u108 108),Z2463,Z2463⟩,Z3208⟩,⟨⟨(R u27 Z945 27),Z4532,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1761 u102 102),Z5411,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2655,(R (R Z7523 u18 18) u82 82),Z2655,Z2655⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1201,(R (R Z4792 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u121 Z2106 121),Z6854,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2865 56),Z7738,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z491,Z3881,Z491,Z491⟩,⟨(R u21 Z1449 21),(R (R Z4892 u8 8) u72 72),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2358,(R (R Z7021 u44 44) u108 108),Z2358,Z2358⟩,⟨(R (R Z3102 u108 108) u123 123),Z7833,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨(R u16 Z685 16),Z4254,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u91 Z1580 91),Z5127,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2537,(R (R Z7214 u18 18) u82 82),Z2537,Z2537⟩,Z3257⟩,⟨⟨(R Z1012 u18 18),Z4662,(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨Z1818,Z5596,Z1818,Z1818⟩,⟨Z2682,(R (R Z7543 u18 18) u82 82),Z2682,Z2682⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3509,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4738 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1863,(R (R Z6717 u18 18) u82 82),Z1863,Z1863⟩,⟨(R u101 Z2738 101),Z7633,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z192 u72 72),Z3750,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1329 u18 18) u25 25),(R (R Z4815 u8 8) u72 72),(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨Z2163,Z6882,Z2163,Z2163⟩,⟨(R u57 Z2916 57),Z7765,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4008 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1513,Z4963,Z1513,Z1513⟩,⟨Z2404,(R (R Z7089 u18 18) u82 82),Z2404,Z2404⟩,Z3172⟩,⟨⟨(R u13 Z737 13),Z4372,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨Z1636,Z5181,Z1636,Z1636⟩,⟨(R Z2592 u82 82),Z7270,(R Z2592 u82 82),(R Z2592 u82 82)⟩,(R u56 Z3278 56)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3570,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1137,(R (R Z4759 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u101 Z1902 101),(R (R Z6795 u18 18) u82 82),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2797,(R (R Z7670 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3811,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1381 91),(R (R Z4847 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z6949 u18 18) u82 82),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R u57 Z2950 57),Z7790,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z605,Z4050,Z605,Z605⟩,⟨Z1535,Z5065,Z1535,Z1535⟩,⟨Z2435,Z7133,Z2435,Z2435⟩,Z3196⟩,⟨⟨(R u16 Z793 16),Z4470,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5353,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2641 u123 123),(R (R (R (R Z7505 u18 18) u44 44) u82 82) u108 108),(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3309⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1181,(R (R Z4779 u8 8) u72 72),Z1181,Z1181⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),Z6834,(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨Z2847,(R (R Z7705 u44 44) u108 108),Z2847,Z2847⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z3862,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u91 Z1421 91),(R (R Z4869 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2329,(R (R Z6994 u44 44) u108 108),Z2329,Z2329⟩,⟨(R u121 Z2982 121),(R (R Z7821 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 (R u13 Z672 13) 16),Z4154,(R u16 (R u13 Z672 13) 16),(R u16 (R u13 Z672 13) 16)⟩,⟨Z1552,Z5093,Z1552,Z1552⟩,⟨(R (R Z2483 u80 80) u108 108),Z7165,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3219⟩,⟨⟨(R u91 Z970 91),Z4548,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1773,Z5443,Z1773,Z1773⟩,⟨(R u56 Z2660 56),(R (R Z7528 u18 18) u82 82),(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3353⟩⟩,⟨⟨⟨Z161,Z3692,Z161,Z161⟩,⟨(R u56 Z1210 56),(R (R Z4797 u8 8) u72 72),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2122,(R (R Z6864 u44 44) u108 108),Z2122,Z2122⟩,⟨(R u56 Z2869 56),Z7745,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z497,(R (R Z3974 u8 8) u72 72),Z497,Z497⟩,⟨(R (R Z1496 u77 77) u89 89),(R (R Z4901 u8 8) u72 72),(R (R Z1496 u77 77) u89 89),(R (R Z1496 u77 77) u89 89)⟩,⟨Z2365,Z7030,Z2365,Z2365⟩,⟨(R u57 Z3110 57),Z7840,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z689,Z4272,Z689,Z689⟩,⟨(R u91 Z1590 91),Z5135,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2558,Z7238,Z2558,Z2558⟩,(R Z3262 u123 123)⟩,⟨⟨Z1022,Z4672,Z1022,Z1022⟩,⟨Z1824,Z5693,Z1824,Z1824⟩,⟨Z2689,(R (R (R (R Z7547 u18 18) u44 44) u82 82) u108 108),Z2689,Z2689⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1097 21),(R (R Z4744 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R Z1868 u108 108),Z6731,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2754 56),Z7646,(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨Z247,Z3757,Z247,Z247⟩,⟨Z1352,(R (R Z4828 u8 8) u72 72),Z1352,Z1352⟩,⟨(R Z2167 u108 108),Z6900,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7771,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4020 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1517,Z4989,Z1517,Z1517⟩,⟨Z2412,(R (R Z7093 u18 18) u82 82),Z2412,Z2412⟩,Z3179⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4412,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1647,Z5190,Z1647,Z1647⟩,⟨Z2606,(R (R Z7275 u44 44) u108 108),Z2606,Z2606⟩,(R u56 Z3282 56)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R Z4765 u8 8) u72 72),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u37 Z1960 37),(R (R (R (R Z6799 u18 18) u44 44) u82 82) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2804 u102 102),Z7675,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z343,Z3828,Z343,Z343⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z4851 u8 8) u72 72),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u37 Z2278 37),(R (R Z6953 u18 18) u82 82),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2954 57),(R (R Z7797 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z615 u108 108),Z4104,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1539,Z5074,Z1539,Z1539⟩,⟨Z2443,Z7137,Z2443,Z2443⟩,Z3200⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4504,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1726,Z5371,Z1726,Z1726⟩,⟨(R Z2646 u123 123),(R (R Z7510 u18 18) u82 82),(R Z2646 u123 123),(R Z2646 u123 123)⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3644,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1193,(R (R Z4784 u8 8) u72 72),Z1193,Z1193⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),Z6840,(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z7715 u44 44) u108 108),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z472,Z3868,Z472,Z472⟩,⟨(R u91 Z1425 91),(R (R Z4875 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2345,Z7000,Z2345,Z2345⟩,⟨(R Z3074 u59 59),(R (R Z7825 u44 44) u108 108),(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨(R u13 Z676 13),Z4184,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u27 Z1559 27),Z5099,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u57 Z2490 57),(R (R Z7206 u18 18) u82 82),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3239⟩,⟨⟨(R u91 Z979 91),Z4588,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1791,Z5470,Z1791,Z1791⟩,⟨(R u56 Z2664 56),(R (R Z7533 u18 18) u82 82),(R u56 Z2664 56),(R u56 Z2664 56)⟩,Z3373⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3712,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u56 Z1219 56),(R (R Z4801 u8 8) u72 72),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2136,(R (R Z6868 u44 44) u108 108),Z2136,Z2136⟩,⟨(R u56 Z2873 56),(R (R Z7750 u44 44) u108 108),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z504,(R (R Z3982 u8 8) u72 72),Z504,Z504⟩,⟨Z1501,Z4906,Z1501,Z1501⟩,⟨Z2374,(R (R Z7039 u18 18) u82 82),Z2374,Z2374⟩,⟨(R u57 Z3123 57),Z7848,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z716,Z4304,Z716,Z716⟩,⟨(R u91 Z1597 91),Z5146,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2567 u18 18),Z7248,(R Z2567 u18 18),(R Z2567 u18 18)⟩,(R u56 Z3266 56)⟩,⟨⟨Z1034,Z4692,Z1034,Z1034⟩,⟨Z1831,Z5735,Z1831,Z1831⟩,⟨(R Z2696 u120 120),(R (R (R (R Z7551 u18 18) u44 44) u82 82) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3447,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1039 u82 82),Z4726,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1848,Z5774,Z1848,Z1848⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7556 u18 18) u82 82),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z182,Z3719,Z182,Z182⟩,⟨Z1238,(R (R Z4807 u8 8) u72 72),Z1238,Z1238⟩,⟨(R Z2143 u44 44),Z6874,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u56 Z2878 56),Z7756,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z510,(R (R Z3994 u8 8) u72 72),Z510,Z510⟩,⟨Z1506,Z4941,Z1506,Z1506⟩,⟨(R Z2381 u102 102),Z7051,(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4328,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u16 Z1620 16),Z5163,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2579,Z7256,Z2579,Z2579⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3545,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1105 21),(R (R Z4752 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1882 37),Z6745,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u56 Z2766 56),Z7651,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z290,Z3778,Z290,Z290⟩,⟨(R (R Z1358 u82 82) u89 89),(R (R Z4836 u8 8) u72 72),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z6910 u44 44) u108 108),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u121 Z2940 121),(R (R Z7777 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z565,(R (R Z4032 u8 8) u72 72),Z565,Z565⟩,⟨Z1524,Z5044,Z1524,Z1524⟩,⟨Z2421,Z7113,Z2421,Z2421⟩,Z3186⟩,⟨⟨(R u16 Z780 16),Z4432,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1656 u80 80),Z5252,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2623,Z7285,Z2623,Z2623⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1152 21),(R (R Z4770 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1971 37),(R (R Z6804 u18 18) u82 82),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 Z2810 56),Z7683,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u1 Z408 1),Z3839,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1398 27),(R (R Z4857 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 (R u13 Z2291 13) 37),Z6976,(R u37 (R u13 Z2291 13) 37),(R u37 (R u13 Z2291 13) 37)⟩,⟨(R u121 Z2975 121),(R (R Z7802 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u13 Z634 13),Z4130,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨Z1544,Z5086,Z1544,Z1544⟩,⟨(R u16 Z2451 16),(R (R Z7153 u44 44) u108 108),(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3205⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),Z4524,(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨Z1752,Z5405,Z1752,Z1752⟩,⟨(R u56 Z2652 56),(R (R Z7519 u18 18) u82 82),(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3665,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1198 u85 85),(R (R Z4789 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2096 121),Z6848,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2862 56),(R (R Z7734 u44 44) u108 108),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z485,Z3877,Z485,Z485⟩,⟨(R u91 Z1430 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2354 u38 38),(R (R Z7018 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R (R Z3099 u108 108) u123 123),(R (R Z7830 u44 44) u108 108),(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨(R u16 Z682 16),Z4228,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u27 Z1570 27),Z5115,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2525 121),(R (R Z7211 u18 18) u82 82),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3247⟩,⟨⟨Z1006,Z4632,Z1006,Z1006⟩,⟨(R Z1813 u103 103),Z5496,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2676,(R (R Z7540 u18 18) u82 82),Z2676,Z2676⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3472,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1047 21),(R (R Z4734 u8 8) u72 72),(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨Z1856,Z5854,Z1856,Z1856⟩,⟨(R u101 Z2729 101),(R (R Z7564 u18 18) u82 82),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z189 u72 72),Z3743,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z4812 u8 8) u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2160,Z6879,Z2160,Z2160⟩,⟨(R u56 Z2884 56),Z7762,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4002 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1510,Z4951,Z1510,Z1510⟩,⟨Z2392,(R (R Z7086 u18 18) u82 82),Z2392,Z2392⟩,(R u121 Z3150 121)⟩,⟨⟨(R u16 (R u13 Z728 13) 16),Z4360,(R u16 (R u13 Z728 13) 16),(R u16 (R u13 Z728 13) 16)⟩,⟨(R u16 Z1626 16),Z5177,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2589 u82 82),Z7261,(R Z2589 u82 82),(R Z2589 u82 82)⟩,(R u56 Z3275 56)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1115,(R (R Z4756 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u101 Z1898 101),Z6758,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2784,(R (R Z7667 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3786,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z4843 u8 8) u72 72),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2214,Z6916,Z2214,Z2214⟩,⟨(R u57 Z2947 57),(R (R Z7781 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4044 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1530,Z5056,Z1530,Z1530⟩,⟨(R Z2432 u103 103),Z7126,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3193⟩,⟨⟨(R u16 Z787 16),Z4460,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5321,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2630,(R (R Z7502 u18 18) u82 82),Z2630,Z2630⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1167,(R (R Z4774 u8 8) u72 72),Z1167,Z1167⟩,⟨Z2011,Z6829,Z2011,Z2011⟩,⟨(R u56 Z2815 56),Z7696,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3859,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1402 27),(R (R Z4865 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2313 101),Z6988,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2979 121),(R (R Z7818 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u13 (R Z643 u5 5) 13),Z4144,(R u13 (R Z643 u5 5) 13),(R u13 (R Z643 u5 5) 13)⟩,⟨Z1549,Z5090,Z1549,Z1549⟩,⟨Z2464,Z7159,Z2464,Z2464⟩,Z3209⟩,⟨⟨(R u27 Z954 27),Z4536,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1762,Z5431,Z1762,Z1762⟩,⟨Z2656,(R (R (R (R Z7524 u18 18) u44 44) u82 82) u108 108),Z2656,Z2656⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3689,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1202,(R (R Z4793 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u121 Z2109 121),(R (R Z6856 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 Z2866 56),(R (R Z7741 u44 44) u108 108),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z492,Z3882,Z492,Z492⟩,⟨(R u21 (R u13 Z1455 13) 21),(R (R Z4893 u8 8) u72 72),(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,⟨Z2359,Z7023,Z2359,Z2359⟩,⟨(R (R Z3103 u108 108) u123 123),Z7834,(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨(R u16 Z686 16),Z4258,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u91 Z1584 91),Z5128,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2541,Z7228,Z2541,Z2541⟩,(R Z3258 u123 123)⟩,⟨⟨Z1014,Z4664,Z1014,Z1014⟩,⟨Z1819,Z5599,Z1819,Z1819⟩,⟨Z2683,(R (R Z7544 u18 18) u82 82),Z2683,Z2683⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3510,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4739 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z1865 u108 108),(R (R Z6724 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u101 Z2740 101),(R (R Z7636 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z193 u72 72),Z3752,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1330 u25 25),(R (R Z4824 u8 8) u72 72),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R Z2164 u108 108),(R (R Z6887 u18 18) u82 82),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2917 57),Z7766,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4012 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1514,Z4964,Z1514,Z1514⟩,⟨Z2406,(R (R Z7090 u18 18) u82 82),Z2406,Z2406⟩,Z3173⟩,⟨⟨(R u13 Z739 13),Z4380,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1641,Z5182,Z1641,Z1641⟩,⟨(R Z2593 u82 82),(R (R Z7272 u44 44) u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,(R u56 Z3279 56)⟩⟩,⟨⟨⟨Z35,Z3572,Z35,Z35⟩,⟨Z1141,(R (R Z4761 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u101 Z1903 101),(R (R Z6796 u18 18) u82 82),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7671 u44 44) u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3816,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1387 91),(R (R Z4848 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z6950 u18 18) u82 82),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R u57 Z2951 57),Z7791,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z612 u80 80),Z4052,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1536,Z5066,Z1536,Z1536⟩,⟨Z2437,Z7134,Z2437,Z2437⟩,Z3197⟩,⟨⟨(R u16 Z796 16),Z4472,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5361,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2642 u123 123),(R (R Z7506 u18 18) u82 82),(R Z2642 u123 123),(R Z2642 u123 123)⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3637,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1182,(R (R Z4781 u8 8) u72 72),Z1182,Z1182⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6835,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2850,(R (R Z7712 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z459,Z3863,Z459,Z459⟩,⟨(R u91 Z1422 91),(R (R Z4870 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2335,Z6995,Z2335,Z2335⟩,⟨Z2998,(R (R Z7822 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u16 (R u13 Z673 13) 16),Z4156,(R u16 (R u13 Z673 13) 16),(R u16 (R u13 Z673 13) 16)⟩,⟨Z1553,Z5095,Z1553,Z1553⟩,⟨(R (R Z2484 u80 80) u108 108),Z7168,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,(R Z3233 u59 59)⟩,⟨⟨(R u91 Z971 91),Z4550,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1787,Z5452,Z1787,Z1787⟩,⟨Z2661,(R (R Z7529 u18 18) u82 82),Z2661,Z2661⟩,Z3355⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3696,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1212,(R (R Z4798 u8 8) u72 72),Z1212,Z1212⟩,⟨Z2124,(R (R Z6865 u44 44) u108 108),Z2124,Z2124⟩,⟨(R u56 Z2870 56),Z7746,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z498,(R (R Z3976 u8 8) u72 72),Z498,Z498⟩,⟨(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R Z4902 u8 8) u72 72),(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R (R Z1498 u77 77) u85 85) u89 89)⟩,⟨Z2367,Z7031,Z2367,Z2367⟩,⟨(R u57 Z3112 57),Z7841,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z691,Z4280,Z691,Z691⟩,⟨(R u91 Z1591 91),Z5136,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2562,Z7239,Z2562,Z2562⟩,(R Z3263 u123 123)⟩,⟨⟨Z1025,Z4676,Z1025,Z1025⟩,⟨Z1825,Z5700,Z1825,Z1825⟩,⟨Z2693,(R (R (R (R Z7548 u18 18) u44 44) u82 82) u108 108),Z2693,Z2693⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3522,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1098 21),(R (R Z4748 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R Z1869 u108 108),(R (R Z6734 u18 18) u82 82),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2755 56),Z7647,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3762,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1354 u82 82) u89 89),(R (R Z4831 u8 8) u72 72),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2168,(R (R Z6903 u18 18) u82 82),Z2168,Z2168⟩,⟨(R u121 Z2931 121),Z7772,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4022 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1518,Z4990,Z1518,Z1518⟩,⟨Z2414,(R (R Z7094 u18 18) u82 82),Z2414,Z2414⟩,Z3180⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4416,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1650,Z5191,Z1650,Z1650⟩,⟨Z2613,(R (R Z7276 u44 44) u108 108),Z2613,Z2613⟩,Z3283⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3598,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1145 u85 85),(R (R Z4766 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1961 37),(R (R Z6800 u18 18) u82 82),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7676,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3829,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1394,(R (R Z4852 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u37 Z2281 37),(R (R Z6956 u18 18) u82 82),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2955 57),(R (R Z7798 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4112,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1540,Z5076,Z1540,Z1540⟩,⟨(R u16 Z2444 16),(R (R Z7138 u44 44) u108 108),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3201⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4508,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R Z1733 u38 38),Z5376,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2647,(R (R Z7512 u18 18) u82 82),Z2647,Z2647⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3645,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1194,(R (R Z4785 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u57 Z2067 57),(R (R Z6841 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7716 u44 44) u108 108),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z475,Z3873,Z475,Z475⟩,⟨(R u91 Z1426 91),(R (R Z4876 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2348,(R (R Z7002 u44 44) u108 108),Z2348,Z2348⟩,⟨(R (R Z3075 u44 44) u59 59),(R (R Z7826 u44 44) u108 108),(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨(R u13 Z678 13),Z4204,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u27 Z1560 27),Z5100,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2493 57),(R (R Z7207 u18 18) u82 82),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3240⟩,⟨⟨(R u91 Z980 91),Z4604,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1799,Z5474,Z1799,Z1799⟩,⟨(R u56 Z2665 56),(R (R Z7534 u18 18) u82 82),(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3375⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3713,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1222 u8 8),(R (R Z4802 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2138 u44 44),Z6870,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u56 Z2874 56),(R (R Z7751 u44 44) u108 108),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z506,(R (R Z3984 u8 8) u72 72),Z506,Z506⟩,⟨Z1502,Z4909,Z1502,Z1502⟩,⟨(R Z2376 u102 102),Z7043,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3132 121),Z7849,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z717,Z4308,Z717,Z717⟩,⟨(R u91 Z1598 91),Z5152,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2568,(R (R Z7250 u44 44) u108 108),Z2568,Z2568⟩,Z3267⟩,⟨⟨Z1035,Z4700,Z1035,Z1035⟩,⟨Z1834,Z5737,Z1834,Z1834⟩,⟨(R Z2698 u120 120),(R (R Z7552 u18 18) u82 82),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3441⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32457 ok32457)
